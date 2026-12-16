import Track4.Sp.Fn.Search.Sweep
import Track4.Sp.Fn.Search.Spec
import HexGraphIso.Nauty.Sparse.Search
import Track4.Shared.Fn.Search.Emit

/-!
# The words a sparse node emits (hand-maintained)

The sparse counterpart of `Track4/Fn/Search/Emit.lean` (namespace `Track4SpEmit`, which the
port script substitutes for `Track4Emit`). The policy-generic laws (`EmSteps`, `emWordsG`,
`emLawFirstG`, `emLawOffG`, `sweepEmFirstG`, `sweepEmG`) are the dense file's (they are stated
for any policy); here:

* `sparse_target_emitted`, `sparse_classify_log`, `sparseSteps`: verbatim copy of the `Sparse`
  section of Clight `NautyVerified/Proofs/Search/Node/Emitted.lean`;
* the dense names at `Sparse.policy`: `sweepEmFirst` (the dense text, with `childP` and the
  sparse `firstChild`), `EmLawFirst`, `emWords_eq`, `emLawFirst`.
-/

namespace Track4SpEmit

open Hex.GraphIso.Nauty
open Track4Emit (EmSteps emitted_of_log gens_of_log emWordsG emLawFirstG EmLawFirstG
  sweepEmFirstG)
open Track4SpSweep (childP firstChild)
open Track4.Sp.NautyState (nautyInf nodeFuel)

variable {n : Nat}

local notation "SState" => Track4.Sp.NautyState.Search

theorem sparse_target_emitted (first : Bool) (g : Sparse.Graph n) (tcLevel level numcells : Nat)
    (st : Sparse.State n) :
    (Sparse.chooseTarget first g tcLevel level numcells st).2.2.2.emitted = st.emitted := by
  unfold Sparse.chooseTarget
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd]
  repeat' first | rfl | split

theorem sparse_classify_log (g : Sparse.Graph n) (level numcells : Nat) (st : Sparse.State n) :
    Emission.log (Sparse.classify g level numcells st).2 = Emission.log st := by
  unfold Sparse.classify
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd, apply_ite Emission.log,
    Hex.GraphIso.Nauty.scatter_eq]
  simp only [Emission.log, ite_self]

/-- The sparse policy's steps leave `emitted` alone. -/
theorem sparseSteps (g : Sparse.Graph n) : EmSteps (P := Sparse.policy (n := n)) g where
  visit _ _ _ := rfl
  record _ _ _ := rfl
  compare _ _ _ := emitted_of_log (Emission.compare_log ..)
  target _ _ _ _ _ := sparse_target_emitted ..
  terminal _ _ := rfl
  classify _ _ _ := emitted_of_log (sparse_classify_log ..)
  classifyGens _ _ _ := gens_of_log (sparse_classify_log ..)
  leaf _ _ _ := rfl
  cheap _ _ _ := emitted_of_log (Emission.cheap_log ..)
  child _ _ _ _ st := emitted_of_log (Emission.child_log _ _ _ _ st)
  afterChild _ _ _ := rfl
  leave _ _ := rfl
  recover inf level st := emitted_of_log (Emission.recover_log inf level st)
  afterSweep first level size index st := by
    show (if first then _ else _ : Sparse.State n).emitted = _
    split
    · exact emitted_of_log (Emission.afterSweep_log first level size index st)
    · exact emitted_of_log (Emission.afterSweep_log first level size index st)



/-- What a first-path sweep emits from vertex `tv` on (the policy's `sweepEmFirstG` in the
dense text). -/
def sweepEmFirst (Em : Bool → Nat → Nat → SState n → List Int) (ctx : Hex.SparseGraph n)
    (level nc tc tv1 : Nat) : Nat → Option Nat → VSet n → SState n → List Int
  | _, none, _, _ => []
  | 0, some _, _, _ => []
  | cfuel + 1, some tv, tcell, st =>
    (if st.orbits[tv]! == tv then Em (tv == tv1) (level + 1) (nc + 1) (childP true level tc tv st)
      else []) ++
      match firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        sweepEmFirst Em ctx level nc tc tv1 cfuel (tcell'.nextElem (some tv)) tcell' st'
      | _ => []

/-- `Em` at first-path nodes: nothing at the first leaf, else the sweep's (the policy's
operations). -/
def EmLawFirst (Em : Bool → Nat → Nat → SState n → List Int) (ctx : Hex.SparseGraph n) : Prop :=
  ∀ level nc st, 1 ≤ level → level ≤ n →
    Em true level nc st =
      let v := Sparse.visit (.ofGraph ctx) level nc st
      let st₁ := recordFirst level v.2.1 v.2.2
      let ct := Sparse.chooseTarget true (.ofGraph ctx) 100 level v.1 st₁
      if v.1 = n then [] else
        sweepEmFirst Em ctx level v.1 ct.1.toNat ((ct.2.1.nextElem none).getD 0) (n + 1)
          (ct.2.1.nextElem none) ct.2.1 (cheapCheck true level ct.2.2.2)

theorem sweepEmFirstG_sparse (Em : Bool → Nat → Nat → SState n → List Int) (ctx : Hex.SparseGraph n)
    (level nc tc tv1 : Nat) :
    ∀ cfuel tv tcell st, sweepEmFirstG (P := Sparse.policy (n := n)) Em (Sparse.Graph.ofGraph ctx)
        level nc tc tv1 cfuel tv tcell st =
      sweepEmFirst Em ctx level nc tc tv1 cfuel tv tcell st
  | _, none, _, _ => by rw [sweepEmFirstG, sweepEmFirst]
  | 0, some _, _, _ => by rw [sweepEmFirstG, sweepEmFirst]
  | cfuel + 1, some tv, tcell, st => by
    rw [sweepEmFirstG, sweepEmFirst]
    simp only [Track4.NautyState.nautyInf, Track4.Sp.NautyState.nautyInf, ← Track4SpSweep.firstChild_eq]
    generalize firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st = r
    rcases r with ⟨_ | _ | _, tcell', st'⟩
    · dsimp only; rw [sweepEmFirstG_sparse]; rfl
    all_goals rfl

theorem EmLawFirst.ofG {Em : Bool → Nat → Nat → SState n → List Int} {ctx : Hex.SparseGraph n}
    (h : EmLawFirstG (P := Sparse.policy (n := n)) Em (Sparse.Graph.ofGraph ctx)) :
    EmLawFirst Em ctx := by
  intro level nc st h1 h2
  rw [h level nc st h1 h2]
  dsimp only
  rw [sweepEmFirstG_sparse]
  rfl

theorem emWords_eq (ctx : Hex.SparseGraph n) :
    Track4.Sp.Search.emWords ctx = emWordsG (P := Sparse.policy (n := n)) (Sparse.Graph.ofGraph ctx) := by
  funext first level numcells st
  rfl

theorem emLawFirst (ctx : Hex.SparseGraph n) : EmLawFirst (Track4.Sp.Search.emWords ctx) ctx :=
  EmLawFirst.ofG (emWords_eq ctx ▸ emLawFirstG (sparseSteps (.ofGraph ctx)))

end Track4SpEmit
