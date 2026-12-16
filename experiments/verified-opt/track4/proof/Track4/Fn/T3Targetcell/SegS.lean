import Track4.Fn.T3Targetcell.SegSscan

/-!
# `t3_targetcell`: S (the starts of the nonsingleton cells, `SegS`) (agent KA)

`segS_ok : SegS` and the stronger `segS'_ok : SegS'` (the post also has `nnt' ≤ n`, which
`SegSdone'` needs).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)
open Track3.Targetcell.KA

set_option maxRecDepth 100000
set_option linter.deprecated false

/-- `cellEnd` stops at or after its start, and before `n` (`ptn[n-1] ≤ level`). -/
theorem KA.cellEnd_bound (P : TP) (hlast : P.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j j' : Nat), j < P.n → cellEnd P.par k j = some j' → j ≤ j' ∧ j' < P.n := by
  intro k
  induction k with
  | zero =>
    intro j j' hj hc
    rw [cellEnd] at hc
    by_cases h : P.par.ptn j > P.par.level
    · rw [if_pos h] at hc; cases hc
    · rw [if_neg h] at hc; cases hc; omega
  | succ k ih =>
    intro j j' hj hc
    rw [cellEnd] at hc
    by_cases h : P.par.ptn j > P.par.level
    · rw [if_pos h] at hc
      have hj1 : j + 1 < P.n := by
        simp only [TP.par_ptn, TP.par_level] at h
        rcases Nat.lt_or_ge (j + 1) P.n with h' | h'
        · exact h'
        · exfalso; rw [show j = P.n - 1 by omega] at h; omega
      have := ih (j + 1) j' hj1 hc
      omega
    · rw [if_neg h] at hc; cases hc; omega

/-- `SegS` with the bound `nnt' ≤ n` in the post. -/
def SegS' [WellFormedLayout t3tcProg] : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k i nnt nnt' : Nat)
    (wp' : Nat → Int),
    Fx P → At t P s fr d → MapS P i nnt d → i ≤ P.n → nnt ≤ i →
    starts P.par k i nnt s.workperm = some (nnt', wp') →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kSdone ∧ At t P { s with workperm := wp' } fr st.data ∧
        ∃ i', MapS P i' nnt' st.data ∧ nnt' ≤ P.n)
      ⟨d, tA kS⟩

end Track3.Targetcell
