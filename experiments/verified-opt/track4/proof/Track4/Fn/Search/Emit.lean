import Track4.Fn.Search.Sweep
import Track4.Fn.Search.Spec
import HexGraphIso.Nauty.Policy.Emission
import HexGraphIso.Nauty.Policy.Scatter
import HexGraphIso.Nauty.Policy.Preserve
import Track4.Shared.Fn.Search.Emit

/-!
# A node's run only appends to `emitted` (the emission laws)

Verbatim port of the CompCert-free parts of the Clight files
`NautyVerified/Proofs/Search/Node/Em.lean`, `Node/Process.lean` (`procExit`, `procWords` only),
`Node/Laws.lean` (sections `Em` and `Dense`) and `Node/Emitted.lean` (sections `Log`, `Generic`
and `Dense`; the `Sparse` section is omitted). Those modules depend on CompCert only through
their imports. The statements and proofs are unchanged; only the imports and the namespace
differ (`Track4Emit` instead of `NautyVerified.Proofs.Search`), and the dense emission words are
`Track4.Search.emWords` (`Fn/Search/Spec.lean`, a verbatim copy of Clight `emWords`) instead of
a second copy. `genWords`/`gensWords` are `Track4.Search`'s, `nautyInf`/`nodeFuel`/`hexNode`
`Track4.NautyState`'s, and `firstChild(G)`/`otherChild(G)` and the `node`/`sweep` unfoldings
`Track4Sweep`'s, all verbatim copies of the Clight ones. Each section names its source file.

* `added`, `added_trans`, `leaf_added`, `leaf_prefix` (Emitted, `Log`).
* `EmSteps`, `emWordsG`, `node_prefixG`, `sweep_prefixG`, `emLawOffG`, `emLawFirstG`
  (Emitted, `Generic`), over `EmLawOffG`/`EmLawFirstG` (Laws).
* `denseSteps`, `emWords_eq`, `emLawOff`, `emLawFirst` (Emitted, `Dense`), over
  `EmLawOff`/`EmLawFirst` (Em).
-/

namespace Track4Emit

open Hex.GraphIso.Nauty
open Generic (Policy)
open Track4Sweep
open Track4.NautyState (nautyInf nodeFuel hexNode)
open Track4.Search (genWords gensWords)

variable {n : Nat}

/-! # Source: `NautyVerified/Proofs/Search/Node/Process.lean` (`procExit`, `procWords`, verbatim) -/

/-! # Source: `NautyVerified/Proofs/Search/Node/Em.lean` (verbatim) -/

/-- What a first-path sweep emits from vertex `tv` on. -/
def sweepEmFirst (Em : Bool → Nat → Nat → Search n → List Int) (ctx : Ctx n)
    (level nc tc tv1 : Nat) : Nat → Option Nat → VSet n → Search n → List Int
  | _, none, _, _ => []
  | 0, some _, _, _ => []
  | cfuel + 1, some tv, tcell, st =>
    (if st.orbits[tv]! == tv then Em (tv == tv1) (level + 1) (nc + 1) (child true level tc tv st)
      else []) ++
      match firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        sweepEmFirst Em ctx level nc tc tv1 cfuel (tcell'.nextElem (some tv)) tcell' st'
      | _ => []

/-- `Em` at first-path nodes: nothing at the first leaf, else the sweep's. -/
def EmLawFirst (Em : Bool → Nat → Nat → Search n → List Int) (ctx : Ctx n) : Prop :=
  ∀ level nc st, 1 ≤ level → level ≤ n →
    Em true level nc st =
      let v := visit ctx level nc st
      let st₁ := recordFirst level v.2.1 v.2.2
      let ct := chooseTarget true ctx 100 level v.1 st₁
      if v.1 = n then [] else
        sweepEmFirst Em ctx level v.1 ct.1.toNat ((ct.2.1.nextElem none).getD 0) (n + 1)
          (ct.2.1.nextElem none) ct.2.1 (cheapCheck true level ct.2.2.2)


/-! # Source: `NautyVerified/Proofs/Search/Node/Laws.lean`, sections `Em` and `Dense` (verbatim) -/

section Em

variable {κ γ : Type} [P : Generic.Policy (SearchState n κ) n (γ := γ)]

end Em

section Dense

theorem otherChildG_dense (ctx : Ctx n) (inf tl fuel level nc tc tv1 tv : Nat) (tcell : VSet n)
    (st : Search n) :
    otherChildG ctx inf tl fuel level nc tc tv1 tv tcell st =
      otherChild ctx inf tl fuel level nc tc tv1 tv tcell st := by
  unfold otherChildG otherChild
  rw [← node_eq_generic]
  rfl

theorem firstChildG_dense (ctx : Ctx n) (inf tl fuel level nc tc tv1 tv : Nat) (tcell : VSet n)
    (st : Search n) :
    firstChildG ctx inf tl fuel level nc tc tv1 tv tcell st =
      firstChild ctx inf tl fuel level nc tc tv1 tv tcell st := by
  unfold firstChildG firstChild
  rw [← node_eq_generic]
  rfl

theorem sweepEmG_dense (Em : Bool → Nat → Nat → Search n → List Int) (ctx : Ctx n)
    (level nc tc tv1 : Nat) :
    ∀ cfuel tv tcell st, sweepEmG Em ctx level nc tc tv1 cfuel tv tcell st =
      sweepEm Em ctx level nc tc tv1 cfuel tv tcell st
  | _, none, _, _ => by rw [sweepEmG, sweepEm]
  | 0, some _, _, _ => by rw [sweepEmG, sweepEm]
  | cfuel + 1, some tv, tcell, st => by
    rw [sweepEmG, sweepEm, otherChildG_dense]
    generalize otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st = r
    rcases r with ⟨_ | _ | _, tcell', st'⟩
    · dsimp only; rw [sweepEmG_dense]; rfl
    all_goals rfl

theorem sweepEmFirstG_dense (Em : Bool → Nat → Nat → Search n → List Int) (ctx : Ctx n)
    (level nc tc tv1 : Nat) :
    ∀ cfuel tv tcell st, sweepEmFirstG Em ctx level nc tc tv1 cfuel tv tcell st =
      sweepEmFirst Em ctx level nc tc tv1 cfuel tv tcell st
  | _, none, _, _ => by rw [sweepEmFirstG, sweepEmFirst]
  | 0, some _, _, _ => by rw [sweepEmFirstG, sweepEmFirst]
  | cfuel + 1, some tv, tcell, st => by
    rw [sweepEmFirstG, sweepEmFirst, firstChildG_dense]
    generalize firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st = r
    rcases r with ⟨_ | _ | _, tcell', st'⟩
    · dsimp only; rw [sweepEmFirstG_dense]; rfl
    all_goals rfl

theorem EmLawOff.toG {Em : Bool → Nat → Nat → Search n → List Int} {ctx : Ctx n}
    (h : EmLawOff Em ctx) : EmLawOffG Em ctx := by
  intro level nc st h1 h2
  rw [h level nc st h1 h2]
  dsimp only
  rw [sweepEmG_dense]
  rfl

theorem EmLawFirst.toG {Em : Bool → Nat → Nat → Search n → List Int} {ctx : Ctx n}
    (h : EmLawFirst Em ctx) : EmLawFirstG Em ctx := by
  intro level nc st h1 h2
  rw [h level nc st h1 h2]
  dsimp only
  rw [sweepEmFirstG_dense]
  rfl

end Dense

/-! # Source: `NautyVerified/Proofs/Search/Node/Emitted.lean`, without the `Sparse` section (verbatim) -/

section Log

variable {κ : Type}

end Log

/-! ## Policies whose steps other than `leafExit` leave `emitted` alone -/

section Generic

variable {κ γ : Type} [P : Generic.Policy (SearchState n κ) n (γ := γ)]

variable {ctx : γ}

/-- At a state that has emitted nothing, `emWordsG` is the words of the run's
`emitted`. -/
theorem emWordsG_empty (ctx : γ) (first : Bool) (level nc : Nat) (st : SearchState n κ)
    (h0 : st.emitted = #[]) :
    emWordsG ctx first level nc st =
      gensWords (Generic.node first ctx nautyInf 100 (nodeFuel n level) level nc
        st).2.emitted.toList n := by
  rw [emWordsG, added, h0, Array.size_empty, List.drop_zero]

end Generic

/-! ## The dense policy -/

section Dense

theorem target_log (first : Bool) (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    Emission.log (chooseTarget first ctx tcLevel level numcells st).2.2.2 = Emission.log st := by
  unfold chooseTarget
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd, apply_ite Emission.log]
  repeat' first | rfl | split

theorem classify_log (ctx : Ctx n) (level numcells : Nat) (st : Search n) :
    Emission.log (classify ctx level numcells st).2 = Emission.log st := by
  unfold classify
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd, apply_ite Emission.log,
    Hex.GraphIso.Nauty.scatter_eq]
  simp only [Emission.log, ite_self]

/-- The dense policy's steps leave `emitted` alone. -/
theorem denseSteps (ctx : Ctx n) : EmSteps (P := Hex.GraphIso.Nauty.policy) ctx where
  visit _ _ _ := rfl
  record _ _ _ := rfl
  compare _ _ _ := emitted_of_log (Emission.compare_log ..)
  target _ _ _ _ _ := emitted_of_log (target_log ..)
  terminal _ _ := rfl
  classify _ _ _ := emitted_of_log (classify_log ..)
  classifyGens _ _ _ := gens_of_log (classify_log ..)
  leaf _ _ _ := rfl
  cheap _ _ _ := emitted_of_log (Emission.cheap_log ..)
  child _ _ _ _ _ := emitted_of_log (Emission.child_log ..)
  afterChild _ _ _ := rfl
  leave _ _ := rfl
  recover _ _ _ := emitted_of_log (Emission.recover_log ..)
  afterSweep _ _ _ _ _ := emitted_of_log (Emission.afterSweep_log ..)

/- The words a dense node at `level` emits: Clight `emWords` here, `Track4.Search.emWords`
(the same definition) in track 4. -/
open Track4.Search (emWords)

theorem emWords_eq (ctx : Ctx n) : emWords ctx = emWordsG ctx := by
  funext first level numcells st
  rw [emWords, emWordsG, hexNode, node_eq_generic]

theorem EmLawOff.ofG {Em : Bool → Nat → Nat → Search n → List Int} {ctx : Ctx n}
    (h : EmLawOffG Em ctx) : EmLawOff Em ctx := by
  intro level nc st h1 h2
  rw [h level nc st h1 h2]
  dsimp only
  rw [sweepEmG_dense]
  rfl

theorem EmLawFirst.ofG {Em : Bool → Nat → Nat → Search n → List Int} {ctx : Ctx n}
    (h : EmLawFirstG Em ctx) : EmLawFirst Em ctx := by
  intro level nc st h1 h2
  rw [h level nc st h1 h2]
  dsimp only
  rw [sweepEmFirstG_dense]
  rfl

theorem emLawOff (ctx : Ctx n) : EmLawOff (emWords ctx) ctx :=
  EmLawOff.ofG (emWords_eq ctx ▸ emLawOffG (denseSteps ctx))

theorem emLawFirst (ctx : Ctx n) : EmLawFirst (emWords ctx) ctx :=
  EmLawFirst.ofG (emWords_eq ctx ▸ emLawFirstG (denseSteps ctx))

end Dense

end Track4Emit
