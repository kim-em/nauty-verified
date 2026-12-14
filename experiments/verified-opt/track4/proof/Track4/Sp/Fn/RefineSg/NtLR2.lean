import Track4.Sp.Fn.RefineSg.NtLR1

/-!
# `refine_sg`'s cell loop, `NtRunSeg` part 2: the insertion's tests (591-598, 569-573, 726-728)
and its join (586-590)

`nr_591`: `lj = lab[j]`, `w3 = HITS[lj]`, `w3 = w1`? (599 or 569). `nr_569`: `w3 = w2`? (717 or
572). `nr_572`: `w3 < w1`? (574 or 726). `nr_726`: `w3 < w2`? (729 or the join 586). `nr_586`:
`++j`, `ptn[j] > level`? (591 or 614).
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

theorem NRegs.mv {P : RP} {i first : Nat} {st : MinSt} {V : BV} {m m' : MachineData}
    (h : NRegs P i first st V m) (hr : m'.regs = m.regs) : NRegs P i first st V m' :=
  ⟨h.s10, h.s70, h.s28, h.s38, h.s48, h.s78, by rw [hr]; exact h.rcx, by rw [hr]; exact h.r9,
    by rw [hr]; exact h.r14, by rw [hr]; exact h.r8, by rw [hr]; exact h.rbp,
    by rw [hr]; exact h.r11⟩

/-- `NJ` across a flag-only step. -/
theorem NJ.mv {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {b : RefineSt P.n}
    {first j : Nat} {st : MinSt} {V : BV} {m m' : MachineData}
    (h : NJ t P T i b first j st V m) (hr : m'.regs = m.regs)
    (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom) (hdf : m'.df = m.df) :
    NJ t P T i b first j st V m' :=
  ⟨h.cm.mv hmem hrom (by rw [hr]) hdf (by rw [hr]) (by rw [hr]) (by rw [hr]), h.regs.mv hr,
    by rw [hr]; exact h.rax, by rw [hr]; exact h.rsi, by rw [hr]; exact h.r13,
    by rw [hr]; exact h.rdi, by rw [hr]; exact h.rdx⟩

theorem NJ.toNS {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {b : RefineSt P.n}
    {first j : Nat} {st : MinSt} {V : BV} {m : MachineData}
    (h : NJ t P T i b first j st V m) : NS t P T i b first j st V m :=
  ⟨h.cm, h.regs, h.rax, h.rsi, h.r13⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **591-598**: `lj = lab[j]`, `w3 = HITS[lj]`, `esi = r13d = j`; `w3 = w1`? -/
theorem nr_591 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hH : NH t P T i b first j st V m) (hj : j < P.n)
    (hlab : st.2.2.2.2[j]! < P.n) (hw : b.hits[st.2.2.2.2[j]!]! ≤ P.n) (hw1 : st.1 ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => NJ t P T i b first j st V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 599 1555) ∧
            b.hits[st.2.2.2.2[j]!]! = st.1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 569 1555) ∧
            b.hits[st.2.2.2.2[j]!]! ≠ st.1)))
      ⟨m, refineSgProg.toExecutable.addrOf 591⟩ := by
  have hC := hH.cm
  have hm := hC.at_.mem
  have hn1 := hF.nm.nlt
  have hl3 : st.2.2.2.2[j]! < P.c3 := by have := hF.c3; omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hj
  obtain ⟨Fw, hFw⟩ := w3_load hm hl3
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab j)))) =
      BitVec.ofNat 64 st.2.2.2.2[j]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.lab _ hj, nr_mstate_lab, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have hwv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 st.2.2.2.2[j]!))) =
      BitVec.ofNat 32 b.hits[st.2.2.2.2[j]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.hits _ hlab, nr_mstate_hits, BitVec.ofInt_natCast]
  have hcx : BitVec.ofNat 32 m.regs.rcx.toNat = BitVec.ofNat 32 st.1 :=
    nr_lo64 _ _ (by omega) hH.regs.rcx
  have hcx2 : m.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.1 := (pk_lo32 _).symm.trans hcx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hC.lab, hH.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    simp only [cellAddr, hC.hitsp, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hwv]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (b.hits[st.2.2.2.2[j]!]! = st.1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hcx, hcx2]
    rw [nr_cmp_eq32 (by omega) (by omega)]
    simp only [decide_eq_decide]
    exact eq_comm
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = m.dmem ∧ s2.rom = m.rom ∧ s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧
      s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.r9 = m.regs.r9 ∧ s2.regs.r14 = m.regs.r14 ∧
      s2.regs.r8 = m.regs.r8 ∧ s2.regs.rbp = m.regs.rbp ∧ s2.regs.r11 = m.regs.r11 ∧
      s2.regs.rax = m.regs.rax ∧
      s2.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 j ∧
      s2.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 j ∧
      s2.regs.rdi.toBitVec = BitVec.ofNat 64 st.2.2.2.2[j]! ∧
      s2.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 b.hits[st.2.2.2.2[j]!]! ∧
      s2.status = sf := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
    · simp only [Track4.Fn.RefineP.pk_sw3264]; exact nr_lo64 _ _ (by omega) hH.rax
    · simp only [Track4.Fn.RefineP.pk_sw3264]; exact nr_lo64 _ _ (by omega) hH.rax
    · simp only [ofNat_toNat_bv]
    · simp only [ofNat_toNat_bv, Track4.Fn.RefineP.pk_sw3264]
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19⟩ := e2
  have hJ : NJ t P T i b first j st V s2 :=
    ⟨hC.mv f1 f2 f3 f4 f5 f6 f7,
      ⟨hH.regs.s10, hH.regs.s70, hH.regs.s28, hH.regs.s38, hH.regs.s48, hH.regs.s78,
        by rw [f8]; exact hH.regs.rcx, by rw [f9]; exact hH.regs.r9, by rw [f10]; exact hH.regs.r14,
        by rw [f11]; exact hH.regs.r8, by rw [f12]; exact hH.regs.rbp,
        by rw [f13]; exact hH.regs.r11⟩,
      by rw [f14]; exact hH.rax, f15, f16, f17, f18⟩
  clear f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  sym =>
  kstep 1
  tactic =>
  by_cases he : b.hits[st.2.2.2.2[j]!]! = st.1
  · simp only [f19, hcnd, decide_eq_true he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inl ⟨rfl, he⟩⟩
  · simp only [f19, hcnd, decide_eq_false he, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inr ⟨rfl, he⟩⟩

set_option maxHeartbeats 4000000 in
/-- **569-571**: `w3 = w2`? (`r9d` holds `cw w2`). -/
theorem nr_569 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : NJ t P T i b first j st V m)
    (hw : b.hits[st.2.2.2.2[j]!]! ≤ P.n) (hw2 : st.2.2.1 ≤ P.n + 2) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => NJ t P T i b first j st V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 717 1555) ∧
            b.hits[st.2.2.2.2[j]!]! = st.2.2.1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 572 1555) ∧
            b.hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)))
      ⟨m, refineSgProg.toExecutable.addrOf 569⟩ := by
  have hn1 := hF.nm.nlt
  have hcs := cw_small (w := st.2.2.1) (show P.n < 2 ^ 30 by omega) hw2
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (b.hits[st.2.2.2.2[j]!]! = st.2.2.1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hJ.rdx,
      hJ.regs.r9]
    rw [nr_cmp_eq32 (by omega) (by omega)]
    simp only [decide_eq_decide]
    rw [eq_comm]; exact cw_eq (show P.n < 2 ^ 30 by omega) hw
  sym =>
  kstep 1
  tactic =>
  by_cases he : b.hits[st.2.2.2.2[j]!]! = st.2.2.1
  · simp only [hcnd, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inl ⟨rfl, he⟩⟩
  · simp only [hcnd, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inr ⟨rfl, he⟩⟩

set_option maxHeartbeats 4000000 in
/-- **572-573**: `w3 < w1`? (`jle` to 726 when not). -/
theorem nr_572 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : NJ t P T i b first j st V m)
    (hw : b.hits[st.2.2.2.2[j]!]! ≤ P.n) (hw1 : st.1 ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => NJ t P T i b first j st V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 726 1555) ∧
            ¬ b.hits[st.2.2.2.2[j]!]! < st.1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 574 1555) ∧
            b.hits[st.2.2.2.2[j]!]! < st.1)))
      ⟨m, refineSgProg.toExecutable.addrOf 572⟩ := by
  have hn1 := hF.nm.nlt
  have hcx : BitVec.ofNat 32 m.regs.rcx.toNat = BitVec.ofNat 32 st.1 :=
    nr_lo64 _ _ (by omega) hJ.regs.rcx
  have hcx2 : m.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.1 := (pk_lo32 _).symm.trans hcx
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (¬ b.hits[st.2.2.2.2[j]!]! < st.1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hJ.rdx,
      hcx, pk_lo32, hcx2]
    rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le, Nat.not_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases he : b.hits[st.2.2.2.2[j]!]! < st.1
  · simp only [hcnd, he, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inr ⟨rfl, by first | exact he | trivial⟩⟩
  · simp only [hcnd, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inl ⟨rfl, he⟩⟩

set_option maxHeartbeats 4000000 in
/-- **726-728**: `w3 < w2`? (`jle` to the join 586 when not). -/
theorem nr_726 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : NJ t P T i b first j st V m)
    (hw : b.hits[st.2.2.2.2[j]!]! ≤ P.n) (hw2 : st.2.2.1 ≤ P.n + 2) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => NJ t P T i b first j st V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 586 1555) ∧
            ¬ b.hits[st.2.2.2.2[j]!]! < st.2.2.1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 729 1555) ∧
            b.hits[st.2.2.2.2[j]!]! < st.2.2.1)))
      ⟨m, refineSgProg.toExecutable.addrOf 726⟩ := by
  have hn1 := hF.nm.nlt
  have hcs := cw_small (w := st.2.2.1) (show P.n < 2 ^ 30 by omega) hw2
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (¬ b.hits[st.2.2.2.2[j]!]! < st.2.2.1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hJ.rdx,
      hJ.regs.r9]
    rw [cond_le32, toInt_ofNat32 hcs, toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le, ← cw_lt (show P.n < 2 ^ 30 by omega) hw hw2, Nat.not_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases he : b.hits[st.2.2.2.2[j]!]! < st.2.2.1
  · simp only [hcnd, he, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inr ⟨rfl, by first | exact he | trivial⟩⟩
  · simp only [hcnd, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inl ⟨rfl, he⟩⟩

set_option maxHeartbeats 8000000 in
/-- **586-590**: `++j`, `++esi`; `ptn[j] > level`? Back to 591 or out (614). -/
theorem nr_586 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hS : NS t P T i b first j st V m) (hj : j < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 591 1555) ∧ P.level < b.ptn[j]! ∧
          NH t P T i b first (j + 1) st V m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 614 1555) ∧ b.ptn[j]! ≤ P.level ∧
          NlM614 t P T i b first (j + 1) st V m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 586⟩ := by
  have hC := hS.cm
  have hm := hC.at_.mem
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hps : b.ptn[j]! < 2147483648 := hC.rep.ptnSmall j hj
  obtain ⟨Fp, hFp⟩ := ptn_load hm hj
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn j))) = BitVec.ofNat 32 b.ptn[j]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.ptn _ hj, nr_mstate_ptn, BitVec.ofInt_natCast]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (j + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hS.rax]
    try bv_omega
  have hrsi : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (j + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hS.rsi,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.r9 = m.regs.r9 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rbp = m.regs.rbp ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := e1
  have hd4 : BitVec.ofInt 64 (Int64.toInt (-4)) = BitVec.ofNat 64 (2 ^ 64 - 4) := rfl
  have h12 : BitVec.ofNat 32 s1.regs.r12.toNat = BitVec.ofNat 32 P.level :=
    nr_lo64 _ _ (by omega) (by rw [e6]; exact hC.level)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e4 ▸ hFp) ?_
    kaddr
    simp only [cellAddr, e13, hS.regs.r11, hrax, hd4,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpa, h12]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (b.ptn[j]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32]
    rw [cond_le32, toInt_ofNat32 hps, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.regs = s1.regs ∧ s2.dmem = s1.dmem ∧ s2.rom = s1.rom ∧ s2.df = s1.df ∧
      s2.status = sf := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5⟩ := e2
  have hN := hC.mv (m' := s2) (f2.trans e4) (f3.trans e3) (by rw [f1, e1]) (f4.trans e2)
    (by rw [f1, e6]) (by rw [f1, e5]) (by rw [f1, e7])
  have hR : NRegs P i first st V s2 := ⟨hS.regs.s10, hS.regs.s70, hS.regs.s28, hS.regs.s38,
    hS.regs.s48, hS.regs.s78, by rw [f1, e8]; exact hS.regs.rcx, by rw [f1, e9]; exact hS.regs.r9,
    by rw [f1, e10]; exact hS.regs.r14, by rw [f1, e11]; exact hS.regs.r8,
    by rw [f1, e12]; exact hS.regs.rbp, by rw [f1, e13]; exact hS.regs.r11⟩
  sym =>
  kstep 1
  tactic =>
  by_cases hp : b.ptn[j]! ≤ P.level
  · simp only [f5, hcnd, decide_eq_true hp, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hp, ⟨hN, hR.s10, hR.s70, hR.s28, hR.s38, hR.s78,
      by rw [f1]; exact hrsi, by rw [f1, e14, Nat.add_sub_cancel]; exact hS.r13, hR.rcx, hR.r14,
      hR.r8, hR.rbp⟩⟩)
  · simp only [f5, hcnd, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, by omega, ⟨hN, hR, by rw [f1]; exact hrax⟩⟩)

end

end Track4.Sp.Fn.RefineSg
