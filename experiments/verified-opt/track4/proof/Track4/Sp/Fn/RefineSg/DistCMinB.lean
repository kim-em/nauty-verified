import Track4.Sp.Fn.RefineSg.DistCMin

/-!
# `CellSeg`: the three-way insertion, the key tests (269-273, 1274-1276)

`mn_269`: `w3 = w2`? (to 1284 / 272); `mn_272`: `w3 < w1`? (to 274 / 1274); `mn_1274`:
`w3 < w2`? (to 1277; else nothing to do, to the join 285: `minStep`'s last case).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- `MJ` across a flag-only step. -/
theorem MJ.mv {t : MachineData} {P : RP} {s : RefineSt P.n} {first j : Nat} {st : MinSt}
    {V : BV} {m m' : MachineData} (h : MJ t P s first j st V m) (hr : m'.regs = m.regs)
    (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom) (hdf : m'.df = m.df) :
    MJ t P s first j st V m' := by
  obtain ⟨r, z, st0, d, dm, ro⟩ := m
  obtain ⟨r', z', st', d', dm', ro'⟩ := m'
  simp only at hr hmem hrom hdf
  subst hr hmem hrom hdf
  obtain ⟨⟨⟨⟨a1, a2, a3⟩, a4, a5⟩, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, b, c1, c2, c3, c4,
    c5, c6⟩ := h
  exact ⟨⟨⟨⟨a1, a2, a3⟩, a4, a5⟩, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    ⟨b.1, b.2, b.3, b.4, b.5, b.6, b.7, b.8⟩, c1, c2, c3, c4, c5, c6⟩

theorem cmp_eq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 b) == BitVec.zero 32) = decide (a = b) := by
  rw [cond_z32]
  by_cases h : a = b
  · simp [h]
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro h'
    apply h
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- **269-271**: `w3 = w2`? (`r9d` holds `cw w2`). -/
theorem mn_269 (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hJ : MJ t P s first j st V m)
    (hw : s.hits[st.2.2.2.2[j]!]! ≤ P.n) (hw2 : st.2.2.1 ≤ P.n + 2) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => MJ t P s first j st V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 1284 1555) ∧
            s.hits[st.2.2.2.2[j]!]! = st.2.2.1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 272 1555) ∧
            s.hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)))
      ⟨m, refineSgProg.toExecutable.addrOf 269⟩ := by
  have hn1 := hF.nm.nlt
  have hcs := cw_small (w := st.2.2.1) (show P.n < 2 ^ 30 by omega) hw2
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (s.hits[st.2.2.2.2[j]!]! = st.2.2.1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hJ.r10,
      hJ.regs.r9]
    rw [cmp_eq32 (by omega) (by omega)]
    simp only [decide_eq_decide]
    rw [eq_comm]; exact cw_eq (show P.n < 2 ^ 30 by omega) hw
  sym =>
  kstep 1
  tactic =>
  by_cases he : s.hits[st.2.2.2.2[j]!]! = st.2.2.1
  · simp only [hcnd, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inl ⟨rfl, he⟩⟩
  · simp only [hcnd, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inr ⟨rfl, he⟩⟩

set_option maxHeartbeats 4000000 in
/-- **272-273**: `w3 < w1`? (`jle` to 1274 when not). -/
theorem mn_272 (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hJ : MJ t P s first j st V m)
    (hw : s.hits[st.2.2.2.2[j]!]! ≤ P.n) (hw1 : st.1 ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => MJ t P s first j st V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 1274 1555) ∧
            ¬ s.hits[st.2.2.2.2[j]!]! < st.1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 274 1555) ∧
            s.hits[st.2.2.2.2[j]!]! < st.1)))
      ⟨m, refineSgProg.toExecutable.addrOf 272⟩ := by
  have hn1 := hF.nm.nlt
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (¬ s.hits[st.2.2.2.2[j]!]! < st.1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hJ.r10,
      hJ.regs.rsi]
    rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le, Nat.not_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases he : s.hits[st.2.2.2.2[j]!]! < st.1
  · simp only [hcnd, he, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inr ⟨rfl, by first | exact he | trivial⟩⟩
  · simp only [hcnd, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inl ⟨rfl, he⟩⟩

set_option maxHeartbeats 4000000 in
/-- **1274-1276**: `w3 < w2`? (`jle` to the join 285 when not). -/
theorem mn_1274 (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hJ : MJ t P s first j st V m)
    (hw : s.hits[st.2.2.2.2[j]!]! ≤ P.n) (hw2 : st.2.2.1 ≤ P.n + 2) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => MJ t P s first j st V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 285 1555) ∧
            ¬ s.hits[st.2.2.2.2[j]!]! < st.2.2.1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 1277 1555) ∧
            s.hits[st.2.2.2.2[j]!]! < st.2.2.1)))
      ⟨m, refineSgProg.toExecutable.addrOf 1274⟩ := by
  have hn1 := hF.nm.nlt
  have hcs := cw_small (w := st.2.2.1) (show P.n < 2 ^ 30 by omega) hw2
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (¬ s.hits[st.2.2.2.2[j]!]! < st.2.2.1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hJ.r10,
      hJ.regs.r9]
    rw [cond_le32, toInt_ofNat32 hcs, toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le, ← cw_lt (show P.n < 2 ^ 30 by omega) hw hw2, Nat.not_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases he : s.hits[st.2.2.2.2[j]!]! < st.2.2.1
  · simp only [hcnd, he, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inr ⟨rfl, by first | exact he | trivial⟩⟩
  · simp only [hcnd, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨hJ.mv rfl rfl rfl rfl, Or.inl ⟨rfl, he⟩⟩

end

end Track4.Sp.Fn.RefineSg
