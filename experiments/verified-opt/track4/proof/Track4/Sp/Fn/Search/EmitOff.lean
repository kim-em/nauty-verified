import Track4.Sp.Fn.Search.Emit
import Track4.Sp.Fn.Search.SweepOff

/-!
# Off-path emission law at `Sparse.policy` (hand-maintained; spOtherA)

Off-path counterparts of `Sp/Fn/Search/Emit.lean`: `procExit`/`procWords` (dense text with
`Track4.Sp.Hx.classify`), `sweepEm` (dense text, `childP`, sparse `otherChild`), `EmLawOff`
(the policy's operations), `sweepEmG_sparse`, `EmLawOff.ofG`, `emLawOff`
(from `Track4Emit.emLawOffG (sparseSteps _)`).
-/

namespace Track4SpEmit

open Hex.GraphIso.Nauty
open Track4Emit (emLawOffG EmLawOffG sweepEmG)
open Track4SpSweep (childP otherChild)
open Track4.Sp.NautyState (nautyInf nodeFuel)
open Track4.Sp.Search (genWords)

variable {n : Nat}

local notation "SState" => Track4.Sp.NautyState.Search

/-- `processnode`'s exit at an off-path node. -/
abbrev procExit (ctx : Hex.SparseGraph n) (level numcells : Nat) (st : SState n) :
    Exit × SState n :=
  leafExit (Track4.Sp.Hx.classify ctx level numcells st).1 level
    (Track4.Sp.Hx.classify ctx level numcells st).2

/-- What `processnode` writes. -/
abbrev procWords (ctx : Hex.SparseGraph n) (level numcells : Nat) (st : SState n) : List Int :=
  if (procExit ctx level numcells st).2.numgenerators = st.numgenerators + 1 then
    genWords (procExit ctx level numcells st).2.workperm n else []

/-- What an off-path sweep emits from vertex `tv` on. -/
def sweepEm (Em : Bool → Nat → Nat → SState n → List Int) (ctx : Hex.SparseGraph n)
    (level nc tc tv1 : Nat) : Nat → Option Nat → VSet n → SState n → List Int
  | _, none, _, _ => []
  | 0, some _, _, _ => []
  | cfuel + 1, some tv, tcell, st =>
    Em false (level + 1) (nc + 1) (childP false level tc tv st) ++
      match otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st with
      | (.done, tcell', st') => sweepEm Em ctx level nc tc tv1 cfuel (tcell'.nextElem (some tv)) tcell' st'
      | _ => []

/-- `Em` at off-path nodes: `processnode`'s words, then, at an internal node, the sweep's. -/
def EmLawOff (Em : Bool → Nat → Nat → SState n → List Int) (ctx : Hex.SparseGraph n) : Prop :=
  ∀ level nc st, 1 ≤ level → level ≤ n →
    Em false level nc st =
      let v := Sparse.visit (.ofGraph ctx) level nc st
      let st₁ := compareCodes level v.2.1 v.2.2
      let ct := Sparse.chooseTarget false (.ofGraph ctx) 100 level v.1 st₁
      let lx := procExit ctx level v.1 ct.2.2.2
      procWords ctx level v.1 ct.2.2.2 ++
        if lx.1 matches .done then
          sweepEm Em ctx level v.1 ct.1.toNat ((ct.2.1.nextElem none).getD 0) (n + 1)
            (ct.2.1.nextElem none) ct.2.1 (cheapCheck false level lx.2)
        else []

theorem sweepEmG_sparse (Em : Bool → Nat → Nat → SState n → List Int) (ctx : Hex.SparseGraph n)
    (level nc tc tv1 : Nat) :
    ∀ cfuel tv tcell st, sweepEmG (P := Sparse.policy (n := n)) Em (Sparse.Graph.ofGraph ctx)
        level nc tc tv1 cfuel tv tcell st =
      sweepEm Em ctx level nc tc tv1 cfuel tv tcell st
  | _, none, _, _ => by rw [sweepEmG, sweepEm]
  | 0, some _, _, _ => by rw [sweepEmG, sweepEm]
  | cfuel + 1, some tv, tcell, st => by
    rw [sweepEmG, sweepEm]
    simp only [Track4.NautyState.nautyInf, Track4.Sp.NautyState.nautyInf, ← Track4SpSweep.otherChild_eq]
    generalize otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st = r
    rcases r with ⟨_ | _ | _, tcell', st'⟩
    · dsimp only; rw [sweepEmG_sparse]
    all_goals rfl

theorem EmLawOff.ofG {Em : Bool → Nat → Nat → SState n → List Int} {ctx : Hex.SparseGraph n}
    (h : EmLawOffG (P := Sparse.policy (n := n)) Em (Sparse.Graph.ofGraph ctx)) :
    EmLawOff Em ctx := by
  intro level nc st h1 h2
  rw [h level nc st h1 h2]
  dsimp only
  rw [sweepEmG_sparse]
  rfl

theorem emLawOff (ctx : Hex.SparseGraph n) : EmLawOff (Track4.Sp.Search.emWords ctx) ctx :=
  EmLawOff.ofG (emWords_eq ctx ▸ emLawOffG (sparseSteps (.ofGraph ctx)))

end Track4SpEmit
