import Track4.Sp.Fn.Nauty.Top5
import Track4.Sp.Fn.Nauty.OrbPure

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-!
# `nauty()`: `orbits[i] = i`, the vector loop and its tail

Blocks of indices 516..548 (`0x4046a7`..`0x404717`):
* `orb_setup` (516 → 525): `{0,1,2,3}` and `{4,4,4,4}` from `.rodata` (`RomInv nautyRoA`),
  `rax = orbits`, `rdx = orbits + 16 (n / 4)`;
* `orb_body`, `orb_jne`, `orb_loop` (525 → 532): four cells per pass (`paddd`, `movups`);
* `orb_ta`, `orb_tl` (536 → 541): the scalar tail's first cell, `edx = t + 1`.
-/

theorem orb_xv {z1 z0 : BitVec 512} {x : BitVec 128} (h : z0.setWidth 128 = x) :
    (BitVec.ofNat 128 (BitVec.replaceLow z1 (BitVec.ofNat 128 z0.toNat)).toNat).toInt = x.toInt := by
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, setWidth_replaceLow _ _ (by decide), h]

theorem orb_xp {z0 z2 : BitVec 512} {j : Nat} (h0 : z0.setWidth 128 = orbV j)
    (h2 : z2.setWidth 128 = orbV4) :
    (BitVec.replaceLow z0 (BitVec.packedBinOp 32 (fun x1 x2 => x1 + x2) (BitVec.ofNat 128 z0.toNat)
      (BitVec.ofNat 128 z2.toNat))).setWidth 128 = orbV (j + 1) := by
  rw [setWidth_replaceLow _ _ (by decide), BitVec.ofNat_toNat, BitVec.ofNat_toNat, h0, h2, ← orbV_succ]

theorem orb_ne (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp [BitVec.zero, BitVec.toNat_sub] at this
    omega

/-- The vector loop's head (index 525) after `j` passes. -/
structure OrbInv (po : BitVec 64) (n : Nat) (v : Nat → Int) (F : Mem 64 → Prop) (j : Nat)
    (s : MachineData) : Prop where
  rcx : s.regs.rcx.toBitVec = po
  rax : s.regs.rax.toBitVec = po + BitVec.ofNat 64 (16 * j)
  rdx : s.regs.rdx.toBitVec = po + BitVec.ofNat 64 (16 * (n / 4))
  x0 : s.zmms.zmm0.setWidth 128 = orbV j
  x2 : s.zmms.zmm2.setWidth 128 = orbV4
  mem : s.dmem =⋆ Eq ((cellBytes 4 (orbW v j) n).At po) ⋆ F

/-- The registers the `orbits` code keeps. -/
structure OrbK (s d : MachineData) : Prop where
  rsp : d.regs.rsp = s.regs.rsp
  df : d.df = s.df
  rbx : d.regs.rbx = s.regs.rbx
  rbp : d.regs.rbp = s.regs.rbp
  r12 : d.regs.r12 = s.regs.r12
  r13 : d.regs.r13 = s.regs.r13
  r14 : d.regs.r14 = s.regs.r14
  r15 : d.regs.r15 = s.regs.r15
  r8 : d.regs.r8 = s.regs.r8
  rom : d.rom = s.rom

theorem OrbK.trans {s d e : MachineData} (h1 : OrbK s d) (h2 : OrbK d e) : OrbK s e :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp,
    h2.r12.trans h1.r12, h2.r13.trans h1.r13, h2.r14.trans h1.r14, h2.r15.trans h1.r15,
    h2.r8.trans h1.r8, h2.rom.trans h1.rom⟩

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
theorem orb_body (s : MachineData) (po : BitVec 64) (n : Nat) (v : Nat → Int) (F : Mem 64 → Prop)
    (j : Nat) (hj : 4 * j + 4 ≤ n) (hn : n < 2 ^ 31) (hpo : po.toNat + 4 * n ≤ 2 ^ 47)
    (hrax : s.regs.rax.toBitVec = po + BitVec.ofNat 64 (16 * j))
    (hrcx : s.regs.rcx.toBitVec = po)
    (hrdx : s.regs.rdx.toBitVec = po + BitVec.ofNat 64 (16 * (n / 4)))
    (hx0 : s.zmms.zmm0.setWidth 128 = orbV j) (hx2 : s.zmms.zmm2.setWidth 128 = orbV4)
    (hm : s.dmem =⋆ Eq ((cellBytes 4 (orbW v j) n).At po) ⋆ F) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 531 ∧
      st.data.status.zf = decide (j + 1 = n / 4) ∧ OrbInv po n v F (j + 1) st.data ∧
      OrbK s st.data) ⟨s, A 525⟩ := by
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 2
  tactic =>
  rename_i vr vst
  have hvr : vr = po + BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [vr, hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add (16 * j) 16, BitVec.add_comm,
      BitVec.add_assoc]
  clear_value vr vst; subst hvr
  have hl : (cellBytes 4 (orbW v j) n).length = 4 * n := cellBytes_length _ _ _
  have hB := Track4.Sp.IO.bytes_focus hm (16 * j) 16 (by rw [hl]; omega) (by rw [hl]; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hB ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero]
    rw [show BitVec.ofInt 64 (Int64.toInt (-16)) = -16#64 by decide,
      show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add (16 * j) 16]
    bv_omega
  case h_len => tactic => simp only [List.length_take, List.length_drop, hl]; omega
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 16 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (po + BitVec.ofNat 64 (16 * j)) 16 (orbV j).toInt := by
    rw [← hdm]
    refine nb_storeInt_congr ?_ ?_
    · simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero]
      rw [show BitVec.ofInt 64 (Int64.toInt (-16)) = -16#64 by decide,
        show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add (16 * j) 16]
      bv_omega
    · exact orb_xv hx0
  subst hdm'
  have hm' := orb_store16 hj hn hm
  generalize Mem.storeInt _ _ _ _ = dm at hm' ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i vc vs
  have hvc : vc = BitVec.ofNat 64 (po.toNat + 16 * (n / 4)) - BitVec.ofNat 64 (po.toNat + 16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [vc, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrdx]
    rw [BitVec.ofNat_add, BitVec.ofNat_add po.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value vc; subst hvc
  have hzf : vs.zf = decide (j + 1 = n / 4) := by
    simp (config := { zetaDelta := true }) only [vs]
    rw [orb_ne _ _ (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value vs
  exact .done _ ⟨rfl, hzf, ⟨hrcx, rfl, hrdx, orb_xp hx0 hx2, hx2, hm'⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem orb_jne (s : MachineData) (b : Bool) (hz : s.status.zf = b)
    (Q : MachineState → Prop)
    (K1 : b = false → Eventually (step1 chunk025.toExecutable) Q ⟨s, A 525⟩)
    (K2 : b = true → Eventually (step1 chunk025.toExecutable) Q ⟨s, A 532⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 531⟩ := by
  sym =>
  kstep 1
  tactic =>
  cases b
  · simp only [hz, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K1 rfl
  · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K2 rfl

/-- The vector loop, from pass `j` to the end. -/
theorem orb_loop (po : BitVec 64) (n : Nat) (v : Nat → Int) (F : Mem 64 → Prop) (s0 : MachineData)
    (hn : n < 2 ^ 31) (hpo : po.toNat + 4 * n ≤ 2 ^ 47) :
    ∀ k j s, n / 4 - j = k → j < n / 4 → OrbInv po n v F j s → OrbK s0 s →
      Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 532 ∧
        OrbInv po n v F (n / 4) st.data ∧ OrbK s0 st.data) ⟨s, A 525⟩ := by
  intro k
  induction k with
  | zero => intro j s hk hj; omega
  | succ k ih =>
    intro j s hk hj hI hK
    refine eventually_trans _ _ _ _ (orb_body s po n v F j (by omega) hn hpo hI.rax hI.rcx hI.rdx
      hI.x0 hI.x2 hI.mem) fun σ ⟨hpc, hzf, hI', hK'⟩ => ?_
    obtain ⟨s1, pc1⟩ := σ
    simp only at hpc hzf hI' hK'
    subst hpc
    refine orb_jne s1 _ hzf _ (fun h => ?_) (fun h => ?_)
    · have : j + 1 ≠ n / 4 := by simpa using h
      exact ih (j + 1) s1 (by omega) (by omega) hI' (hK.trans hK')
    · have e : j + 1 = n / 4 := by simpa using h
      rw [e] at hI'
      exact .done _ ⟨rfl, hI', hK.trans hK'⟩

theorem orbW_zero (v : Nat → Int) : orbW v 0 = v := by
  funext i; simp [orbW]

set_option maxHeartbeats 1000000 in
theorem orb_setup (s : MachineData) (po : BitVec 64) (n : Nat) (v : Nat → Int) (F : Mem 64 → Prop)
    (hn4 : 4 ≤ n) (hn : n < 2 ^ 31) (hpo : po.toNat + 4 * n ≤ 2 ^ 47)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hrcx : s.regs.rcx.toBitVec = po)
    (hrom : s.rom = sparseImage.romMem) (hab : Absent nautyRoA 64 s.dmem)
    (hm : s.dmem =⋆ Eq ((cellBytes 4 v n).At po) ⋆ F) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 525 ∧
      OrbInv po n v F 0 st.data ∧ OrbK s st.data) ⟨s, A 516⟩ := by
  sym =>
  kstep 2
  tactic =>
  rw [show (Layout.apply chunk025 chunk025_layout.toLayout).addrOf 518 = (0x4046b2 : Int64) from
    (A_eq 518).trans (by decide)]
  simp only [rip_addr]
  rw [show ((0x4046b2 : Int64) + 51582).toBitVec = 0x411030#64 from by decide]
  rw [orb_loadAvx_rom _ _ orbRo0 _ (by decide) (by simpa using hab 0 (by decide))
    (by rw [show _ = sparseImage.romMem from hrom]; exact sparse_orbRo0)]
  rw [show (0x4046b2 : Int64) = (Layout.apply chunk025 chunk025_layout.toLayout).addrOf 518 from
    ((A_eq 518).trans (by decide)).symm]
  sym =>
  kstep 1
  tactic =>
  rw [show (Layout.apply chunk025 chunk025_layout.toLayout).addrOf 519 = (0x4046ba : Int64) from
    (A_eq 519).trans (by decide)]
  simp only [rip_addr]
  rw [show ((0x4046ba : Int64) + 51606).toBitVec = 0x411050#64 from by decide]
  rw [orb_loadAvx_rom _ _ orbRo4 _ (by decide) (by simpa using hab 32 (by decide))
    (by rw [show _ = sparseImage.romMem from hrom]; exact sparse_orbRo4)]
  rw [show (0x4046ba : Int64) = (Layout.apply chunk025 chunk025_layout.toLayout).addrOf 519 from
    ((A_eq 519).trans (by decide)).symm]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  rename_i vd _
  have h8 := congrArg BitVec.toNat hr8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at h8
  have hvd : vd = BitVec.ofNat 32 (n / 4 - 1) := by
    simp (config := { zetaDelta := true }) only [vd]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth]
    omega
  clear_value vd; subst hvd
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ⟨hrcx, ?_, ?_, (setWidth_replaceLow _ _ (by decide)).trans orbV_zero,
    (setWidth_replaceLow _ _ (by decide)).trans orbV4_eq, by rw [orbW_zero]; exact hm⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · show s.regs.rcx.toBitVec = _
    rw [hrcx]; simp
  · simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h16 : BitVec.ofInt 64 (Int64.toInt 16) = 16#64 := by decide
    have hs : BitVec.setWidth 64 (BitVec.ofNat 32 (n / 4 - 1)) <<< 4 = BitVec.ofNat 64 (16 * (n / 4 - 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hrcx, hs, h16, ofInt_toInt_mul, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
      BitVec.mul_one, BitVec.add_assoc, show (16#64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
      show 16 * (n / 4 - 1) + 16 = 16 * (n / 4) by omega]

set_option maxHeartbeats 1000000 in
theorem orb_ta (s : MachineData) (po : BitVec 64) (n t : Nat) (w : Nat → Int) (F : Mem 64 → Prop)
    (ht : t < n) (hn : n < 2 ^ 31) (hpo : po.toNat + 4 * n ≤ 2 ^ 47)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 t) (hrcx : s.regs.rcx.toBitVec = po)
    (hm : s.dmem =⋆ CellsAt 4 po w n ⋆ F) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 540 ∧ OrbK s st.data ∧
      st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rax = s.regs.rax ∧
      st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * t) ∧
      (st.data.dmem =⋆ CellsAt 4 po (upd w t (t : Int)) n ⋆ F)) ⟨s, A 536⟩ := by
  obtain ⟨F1, hc⟩ := CellsAt.load hm ht
  sym =>
  kstep 2
  tactic =>
  simp only [ae_u32, hrax, ae_sx _ (show t < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hc ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrcx]
    rw [idx_addrK 4 t (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 4 po t) 4 (t : Int) := by
    rw [← hdm]
    refine nb_storeInt_congr ?_ ?_
    · simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrcx]
      rw [idx_addrK 4 t (by omega)]; rfl
    · rw [ae_u32, hrax, toInt_ofNat32 (by omega)]
  subst hdm'
  have hm2 := CellsAt.store hm ht (t : Int)
  generalize Mem.storeInt _ _ _ _ = dm at hm2 ⊢
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, hm2⟩
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add]
  rw [idx_addrK 4 t (by omega)]

theorem rt_lea1 (x : BitVec 64) (t : Nat) (hx : x.setWidth 32 = BitVec.ofNat 32 t) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x + BitVec.ofInt 64 (1 : Int64).toInt))) =
      BitVec.ofNat 32 (t + 1) := by
  have e1 : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := rfl
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), e1, BitVec.setWidth_add _ _ (by omega), hx,
    show BitVec.setWidth 32 (1#64) = 1#32 from rfl, BitVec.ofNat_add, BitVec.setWidth_eq]

set_option maxHeartbeats 1000000 in
theorem orb_tl (s : MachineData) (t : Nat) (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 t) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 541 ∧
      ∃ v : UInt64, st.data = { s with regs := { s.regs with rdx := v } } ∧
        v.toBitVec.setWidth 32 = BitVec.ofNat 32 (t + 1)) ⟨s, A 540⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  exact .done _ ⟨rfl, _, rfl, rt_lea1 _ t hrax⟩

end
end Track4.Sp.Fn.NautyBody
