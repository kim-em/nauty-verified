import NautyVerified.Proofs.RefineCells.Model
import NautyVerified.Spec.Setwords
import HexGraphIso.Nauty.Spec.Equivariance

/-!
# The model's state against HexGraphIso's refinement state

`Corr M s st`: the model state `s` (`RefineCells.St`) holds HexGraphIso's
refinement state `st` on `n` vertices with `M` words per set: `lab` and `ptn`
below `n`, the active set, and the scalars.

`RunHex` and `BoundsHex` are the two pure facts `refine`'s proof takes about the
model and `refineNontrivial`; `Proofs/RefineCells/Hex.lean` proves them
(`run_refineNontrivial`, `refineNontrivial_bounds`).
-/

namespace NautyVerified.RefineCells

open NautyVerified.Spec Hex.GraphIso.Nauty

/-- The model state `s` holds the refinement state `st`. -/
structure Corr {n : Nat} (M : Nat) (s : St) (st : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < n, s.ptn i = (st.ptn[i]! : Int)
  active : SetRep s.active M st.active
  numcells : s.numcells = st.numcells
  hint : s.hint = st.hint
  maxpos : s.maxpos = st.maxpos
  longcode : s.longcode = st.longcode

/-- On the state of a nontrivial-splitter pass after `workset` is built and the
splitter size is mashed into the code, the model runs and leaves the state of
`refineNontrivial`. -/
def RunHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {level split1 split2 : Nat} {st : RefineSt n} {P : Par} {s : St},
    P.n = n → P.level = (level : Int) → level < 2 ^ 31 → 64 * P.m < 2 ^ 31 → n < 2 ^ 30 →
    (∀ v < n, SetRep (fun k => P.g (v * P.m + k)) P.m ctx.g[v]!) →
    SetRep P.ws P.m (worksetOf n st.lab split1 split2) →
    (∀ k < P.m, (k < P.wlo ∨ P.wlo + P.wn ≤ k) → P.ws k = 0) →
    0 < P.wn → P.wlo + P.wn ≤ P.m →
    StOk n level st → st.numcells < n → split1 < split2 → split2 < n →
    Corr P.m s { st with longcode := mash st.longcode (split2 - split1 + 1) } →
    ∃ s', run P s = some s' ∧ Corr P.m s' (refineNontrivial ctx level split1 split2 st)

/-- The bounds `refine` needs after a nontrivial-splitter pass. -/
def BoundsHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {level split1 split2 : Nat} {st : RefineSt n},
    StOk n level st → (∀ i < n, st.ptn[i]! < 2147483648) → level < 2147483648 →
    st.numcells < n → st.hint < n → st.maxpos < n → split1 < split2 → split2 < n →
    let st' := refineNontrivial ctx level split1 split2 st
    StOk n level st' ∧ (∀ i < n, st'.ptn[i]! < 2147483648) ∧ st'.numcells < 2 * n ∧
      st'.hint < n ∧ st'.maxpos < n ∧ st'.longcode < 32768

end NautyVerified.RefineCells
