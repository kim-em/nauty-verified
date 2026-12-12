import Track4.Fn.Refine.NontrivWiden2

/-!
# The nontrivial pass: the member loop's tail

`L4081af`: `bucket[c]++`, `count[i] = c` (through `0x10`), `0x10 += 4`, `r14 += 4`, and the loop
test `r14 ≠ &lab[cell2 + 1]` (`jne` back to `L4080c0`).
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

theorem nt_cell_sub_eq (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 60) (hy : y < 2 ^ 60) :
    (cellAddr 4 a x - cellAddr 4 a y == BitVec.zero 64) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp [BitVec.zero]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have h2 : cellAddr 4 a x = cellAddr 4 a y := by
      have := congrArg (· + cellAddr 4 a y) he
      simpa [BitVec.sub_add_cancel, BitVec.zero] using this
    simp only [cellAddr] at h2
    have h3 := congrArg (fun z => -a + z) h2
    simp only [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add] at h3
    replace h2 := h3
    have := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem nt_inc32 {b : Nat} (hb : b + 1 < 2 ^ 31) :
    (BitVec.ofInt 32 (b : Int) + 1#32).toInt = (b : Int) + 1 := by
  rw [BitVec.ofInt_natCast, ← BitVec.ofNat_add]
  exact toInt_ofNat32 hb

/-- What `L4081af` leaves: `bucket[c]++`, `count[i] = c`, `0x10 = &count[i + 1]`, and
`r14 = &lab[i + 1]`. -/
def ntV6 (V : BV) (P : RP) (c i : Nat) : BV :=
  { V with bk := upd V.bk c (V.bk c + 1), cnt := upd V.cnt i c, fr := setF V.fr .s10 (cellAddr 4 P.pcnt (i + 1)).toInt }

structure B286 (P : RP) (V : BV) (c i : Nat) (s s1 : MachineData) : Prop where
  mem : s1.dmem =⋆ Body P (ntV6 V P c i)
  abs : Absent bitTbl 512 s1.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .r14] s s1
  r14 : s1.regs.r14.toBitVec = cellAddr 4 P.pl (i + 1)

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
theorem nt_b286 (P : RP) (V : BV) (c i e b : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc : c ≤ P.n) (hie : i ≤ e) (hen : e < P.n)
    (hb : V.bk c = (b : Int)) (hbn : b + 1 < 2 ^ 31)
    (h10 : BitVec.ofInt 64 (V.fr .s10) = cellAddr 4 P.pcnt i)
    (h38 : BitVec.ofInt 64 (V.fr .s38) = cellAddr 4 P.pl (e + 1))
    (hrbp : s.regs.rbp.toBitVec = cellAddr 4 P.pB c)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr14 : s.regs.r14.toBitVec = cellAddr 4 P.pl i)
    (hk : ∀ s1 : MachineData, B286 P V c i s s1 →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if i < e then 217 else 295)⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 286⟩ := by
  generalize hA : refineProg.toExecutable.addrOf (if i < e then 217 else 295) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F10, hF10⟩ := fr_load hm .s10
  obtain ⟨Fb, hFb⟩ := bk_load hm (show c < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF10 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h10]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    kaddr; rw [hrbp]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hb]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hFb ?_
    kaddr; rw [hrbp]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  rw [BitVec.add_comm 1#32, nt_inc32 hbn] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with bk := upd V.bk c ((b : Int) + 1) }) ∧ Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_bst hm habs (show c < P.n + 2 by omega) (by kaddr; rw [hrbp]) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  rename_i v14 st14
  have hv14 : v14 = cellAddr 4 P.pl (i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr14]
    exact nt_cell4_succ _ _
  clear_value v14 st14
  subst hv14
  obtain ⟨Fc, hFc⟩ := cnt_load hm1 (show i < P.n by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFc ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  simp only [nt_u32, hrbx, toInt_ofNat32 (show c < 2 ^ 31 by omega)] at hdm
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P { V with bk := upd V.bk c ((b : Int) + 1), cnt := upd V.cnt i c }) ∧
      Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_cst hm1 habs1 (show i < P.n by omega) (by kaddr) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  rename_i vax stax
  have hvax : vax = cellAddr 4 P.pcnt (i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact nt_cell4_succ _ _
  clear_value vax stax
  subst hvax
  obtain ⟨F10', hF10'⟩ := fr_load hm2 .s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF10' ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm3
  simp only [ofNat_toNat_bv] at hdm
  obtain ⟨hm3, habs3⟩ : (dm3 =⋆ Body P (ntV6 V P c i)) ∧ Absent bitTbl 512 dm3 := by
    rw [← hdm, ntV6, hb]
    exact nt_fst hm2 habs2 .s10 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  obtain ⟨F38, hF38⟩ := fr_load hm3 .s38
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF38 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, ntV6, Track4.NautyState.setF, reduceCtorEq, ↓reduceIte, h38]
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  have hz : st.zf = decide (i + 1 = e + 1) := by
    rw [← hst]
    simp only [ofNat_toNat_bv]
    exact nt_cell_sub_eq P.pl (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hi : i < e
  · simp only [show ¬ (i + 1 = e + 1) by omega, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
    simp only [hi, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ ⟨hm3, habs3, rfl, rfl, by regk, rfl⟩
  · obtain rfl : i = e := by omega
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    simp only [hi, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ ⟨hm3, habs3, rfl, rfl, by regk, rfl⟩

end

end Track4.Fn.RefineP
