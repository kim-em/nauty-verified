import Track4.Sp.Fn.RefineSg.NtLTI

/-!
# `NtTailSeg`, part J: a one-vertex fragment (1136-1139) and the fragment loop's latch (1100-1103)

`lt_1136`: `CELLSTART[lab[l]] = n`, to 1100 (`ltPost` of a one-vertex run). `lt_1100`: back to
the loop head (1045) while `k < last - 1`, else to the exit (1104).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- `R1` (from 1067) as `FE` at `l` with `rdx`. -/
theorem R1.fe {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat}
    {s : RefineSt P.n} {bp : Option Nat} {bs l : Nat} {V : BV} {m : MachineData}
    (h : R1 t P T i first last s bp bs l V m) : FE t P T i first last s bp bs l V m :=
  ⟨h.ti.tc, h.ti.s24, h.ti.rdi, h.ti.r8, h.rbp, h.ti.s48, h.ti.s28, h.ti.s38, h.ti.r12, h.ti.r10⟩

/-- `FE` with `cellend[l] = r` and `CELLSTART[lab[l]] = v` (memory given). -/
theorem FE.st {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat}
    {s : RefineSt P.n} {bp : Option Nat} {bs k : Nat} {V : BV} {m m' : MachineData}
    (h : FE t P T i first last s bp bs k V m) (l r v : Nat) (hx : s.lab[l]! < P.n)
    (hcs : s.cellstart.size = P.n)
    (hmem : m'.dmem =⋆ Body P { V with w1 := upd V.w1 s.lab[l]! (v : Int) })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11)
    (h13 : m'.regs.r13 = m.regs.r13) (hdi : m'.regs.rdi = m.regs.rdi)
    (h8 : m'.regs.r8 = m.regs.r8) (h12 : m'.regs.r12 = m.regs.r12) (h10 : m'.regs.r10 = m.regs.r10)
    (hbp : m'.regs.rbp = m.regs.rbp) :
    FE t P T i first last { { s with cellend := s.cellend.set! l r } with
        cellstart := s.cellstart.set! s.lab[l]! v } bp bs k
      { V with w1 := upd V.w1 s.lab[l]! (v : Int) } m' where
  tc := TC.mvq h.tc (lt_starts_rep (h.tc.rq.ce (s.cellend.set! l r)) hx hcs) rfl rfl rfl rfl hmem
    hab hrom hrsp hdf h15 hbx h11 h13
  s24 := h.s24
  rdi := by rw [hdi]; exact h.rdi
  r8 := by rw [h8]; exact h.r8
  rbp := by rw [hbp]; exact h.rbp
  s48 := h.s48
  s28 := h.s28
  s38 := h.s38
  r12 := by rw [h12]; exact h.r12
  r10 := by rw [h10]; exact h.r10

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1136-1139**: a one-vertex fragment, `CELLSTART[lab[l]] = n`; to 1100. -/
theorem lt_1136 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs l : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hE : FE t P T i first last s bp bs l V m)
    (hrdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * s.lab[l]!)) (hlab : s.lab[l]! < P.n)
    (hcs : s.cellstart.size = P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V', m'.pc = refineSgProg.toExecutable.addrOf (min 1100 1555) ∧
        FE t P T i first last (ltPost l bp bs (s, l)).1 (ltPost l bp bs (s, l)).2.1
          (ltPost l bp bs (s, l)).2.2.1 l V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1136⟩ := by
  have hC := hE.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  obtain ⟨bsN, FN, hbl, hbv, hFN⟩ := pk_n_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFN ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hbv]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax1 : s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
    subst hs1
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
      pk_ofInt32_nat]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rbp = m.regs.rbp ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.regs.r11 = m.regs.r11 ∧ s1.regs.rdx = m.regs.rdx ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r10 = m.regs.r10 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := e1
  rw [← e4] at hm hab
  have hc1 : s.lab[l]! < P.c1 := Nat.lt_of_lt_of_le hlab hF.c1
  have hca : cellAddr 4 P.p1 s.lab[l]! =
      s1.regs.r11.toBitVec + s1.regs.rdx.toBitVec * BitVec.ofInt 64 ((1 : Nat) : Int) := by
    rw [e11, hC.r11, e12, hrdx, cellAddr, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
      BitVec.mul_one]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w1_load hm hc1).choose_spec ?_
    kaddr; first | exact hca | exact hca.symm | (rw [hca])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 s.lab[l]!) 4 (P.n : Int) := by
    rw [← hX]; congr 1
    · kaddr; first | exact hca | exact hca.symm | (rw [hca])
    · exact lt_st32 (by omega) _ hrax1
  clear hX
  obtain ⟨hm1, hab1⟩ := bw1_st hm hab hc1 hX'.symm rfl
  sym =>
  kstep 1
  tactic =>
  rw [lt_post_one]
  refine pk_ckpt fun s2 hs2 => ?_
  have f1 : s2.regs = s1.regs ∧ s2.dmem = dm1 ∧ s2.rom = s1.rom ∧ s2.df = s1.df := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4⟩ := f1
  rw [← f2] at hm1 hab1
  exact .done _ ⟨_, rfl, hE.st l l P.n hlab hcs hm1 hab1 (by rw [f3, e3]) (by rw [f1, e1])
    (by rw [f4, e2]) (by rw [f1, e5]) (by rw [f1, e7]) (by rw [f1, e11]) (by rw [f1, e10])
    (by rw [f1, e13]) (by rw [f1, e8]) (by rw [f1, e6]) (by rw [f1, e14]) (by rw [f1, e9])⟩

set_option maxHeartbeats 8000000 in
/-- **1100-1103**: `rdi = |queue|`; to the loop head (1045) or the exit (1104). -/
theorem lt_1100 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hE : FE t P T i first last s bp bs k V m) (hq : 0 < s.queue.size) (hkn : k < P.n)
    (hln : last ≤ P.n) (hl1 : 1 ≤ last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 1045 1555) ∧
          k < last - 1 ∧ FH t P T i first last s bp bs k V m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1104 1555) ∧ ¬ k < last - 1 ∧
          FX t P T i first last s bp V m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1100⟩ := by
  have hC := hE.tc
  have hn1 := hF.nm.nlt
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (k < last - 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hC.r13, hE.rbp]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt, decide_eq_decide] <;> omega
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 s.queue.size := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hE.rdi]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rbp = m.regs.rbp ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r10 = m.regs.r10 ∧ s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  have hC1 : TC t P T i first last s V s1 :=
    TC.mvq hC hC.rq rfl rfl rfl rfl (by rw [e4]; exact hC.at_.mem)
      (by rw [e4]; exact hC.at_.mach.rom.2) e3 e1 e2 e5 e7 e11 e10
  sym =>
  kstep 1
  tactic =>
  simp only [e13]
  by_cases hc : k < last - 1
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, hc, ⟨hC1, hrdi, by rw [e8]; exact hE.r8, by rw [e9]; exact hE.rbp,
      hE.s48, hE.s28, hE.s38, by rw [e6]; exact hE.r12, by rw [e12]; exact hE.r10⟩⟩)
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hc, ⟨hC1, hE.s24, by rw [e8]; exact hE.r8, hE.s48, hE.s38⟩⟩)

end
end Track4.Sp.Fn.RefineSg
