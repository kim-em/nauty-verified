import Track4.Sp.Fn.T3Triv.BPartD

/-!
# TPMC half B: the partition's jumps (116, 125, 134, 135)

`bpa_j116` (`je .Ltp_hb`), `bpa_j125` (`jne .Ltp_ub`), `bpa_j134` (`jne .Ltp_ub`, then
`jmp .Ltp_hb`): from `TPP k` with `zf` = the hit test to 117 (untouched) or 126 (touched).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

/-- The partition's two loaded points. -/
abbrev TPX [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (W : Nat → Int) (q k : Nat) (m : MachineState) : Prop :=
  (m.pc = tA 117 ∧ ¬ tlhit (tlu P st split W q) (tlL P st split)[q]! k ∧
    ∃ V, TPP t P st split W q k V m.data) ∨
  (m.pc = tA 126 ∧ tlhit (tlu P st split W q) (tlL P st split)[q]! k ∧
    ∃ V, TPP t P st split W q k V m.data)

set_option maxHeartbeats 2000000 in
theorem bpa_j116 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q k : Nat) (V : BV) (s : MachineData)
    (hS : TPP t P st split W q k V s)
    (hz : s.status.zf = decide (tlhit (tlu P st split W q) (tlL P st split)[q]! k)) :
    Eventually (step1 tpProg.toExecutable) (TPX t P st split W q k) ⟨s, tA 116⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hz]
  by_cases hh : tlhit (tlu P st split W q) (tlL P st split)[q]! k
  · simp only [decide_eq_true hh, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hh, V, hS⟩)
  · simp only [decide_eq_false hh, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, hh, V, hS⟩)

set_option maxHeartbeats 2000000 in
theorem bpa_j125 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q k : Nat) (V : BV) (s : MachineData)
    (hS : TPP t P st split W q k V s)
    (hz : s.status.zf = decide (tlhit (tlu P st split W q) (tlL P st split)[q]! k)) :
    Eventually (step1 tpProg.toExecutable) (TPX t P st split W q k) ⟨s, tA 125⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hz]
  by_cases hh : tlhit (tlu P st split W q) (tlL P st split)[q]! k
  · simp only [decide_eq_true hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hh, V, hS⟩)
  · simp only [decide_eq_false hh, Bool.not_false, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, hh, V, hS⟩)

set_option maxHeartbeats 2000000 in
theorem bpa_j134 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q k : Nat) (V : BV) (s : MachineData)
    (hS : TPP t P st split W q k V s)
    (hz : s.status.zf = decide (tlhit (tlu P st split W q) (tlL P st split)[q]! k)) :
    Eventually (step1 tpProg.toExecutable) (TPX t P st split W q k) ⟨s, tA 134⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hz]
  by_cases hh : tlhit (tlu P st split W q) (tlL P st split)[q]! k
  · simp only [decide_eq_true hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨rfl, hh, V, hS⟩)
  · simp only [decide_eq_false hh, Bool.not_false, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, hh, V, hS⟩)

end Track4.Sp.Fn.T3Triv
