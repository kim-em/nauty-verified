import NautyVerified.Proofs.RefineCells.Model
import NautyVerified.Spec.Setwords
import HexGraphIso.Nauty.Spec.Equivariance
import NautyVerified.Proofs.Refine.CellList
import NautyVerified.Proofs.RefineCells.Posp
import NautyVerified.Proofs.Refine.GSymm

/-!
# The model's state against HexGraphIso's refinement state

`Corr M s st`: the model state `s` (`RefineCells.St`) holds HexGraphIso's
refinement state `st` on `n` vertices with `M` words per set: `lab` and `ptn`
below `n`, the active set, and the scalars.

`RunHex` and `BoundsHex` are the two pure facts `refine`'s proof takes about the
model and `refineNontrivial`. `Proofs/RefineCells/Hex.lean` proves `BoundsHex`
(`refineNontrivial_bounds`) and `RunPlainHex` (`plain_refineNontrivial`), the same
fact for the plain walk over every cell; `Proofs/RefineCells/HexList.lean` proves
`RunHex` (`run_refineNontrivial`) from it, for the list walk on a valid list
(`Refine/CellList.lean`).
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
splitter size is mashed into the code, the plain walk over every cell runs on the
model's domain and leaves the state of `refineNontrivial`. -/
def RunPlainHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {level split1 split2 : Nat} {st : RefineSt n} {P : Par} {s : St},
    P.n = n → P.level = (level : Int) → level < 2 ^ 31 → 64 * P.m < 2 ^ 31 → n < 2 ^ 30 →
    (∀ v < n, SetRep (fun k => P.g (v * P.m + k)) P.m ctx.g[v]!) →
    NautyVerified.Proofs.Refine.GSymm ctx →
    SetRep P.ws P.m (worksetOf n st.lab split1 split2) →
    (∀ k < P.m, (k < P.wlo ∨ P.wlo + P.wn ≤ k) → P.ws k = 0) →
    0 < P.wn → P.wlo + P.wn ≤ P.m →
    StOk n level st → st.numcells < n → split1 < split2 → split2 < n →
    Corr P.m s { st with longcode := mash st.longcode (split2 - split1 + 1) } →
    Dom P s ∧ ∃ s', cellsPlain P P.n 0 s = some s' ∧ Corr P.m s' (refineNontrivial ctx level split1 split2 st)

/-- On the state of a nontrivial-splitter pass after `workset` is built and the
splitter size is mashed into the code, with `count` holding the list of cells of `st`
and `posp` each cell's end (`PospI`), the model runs, leaves the state of
`refineNontrivial`, leaves in `count` the list of cells of the new partition, and in `posp`
each of its cells' ends. -/
def RunHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {level split1 split2 : Nat} {st : RefineSt n} {P : Par} {s : St},
    P.n = n → P.level = (level : Int) → level < 2 ^ 31 → 64 * P.m < 2 ^ 31 → n < 2 ^ 30 →
    (∀ v < n, SetRep (fun k => P.g (v * P.m + k)) P.m ctx.g[v]!) →
    NautyVerified.Proofs.Refine.GSymm ctx →
    SetRep P.ws P.m (worksetOf n st.lab split1 split2) →
    (∀ k < P.m, (k < P.wlo ∨ P.wlo + P.wn ≤ k) → P.ws k = 0) →
    0 < P.wn → P.wlo + P.wn ≤ P.m →
    StOk n level st → st.numcells < n → split1 < split2 → split2 < n →
    Corr P.m s { st with longcode := mash st.longcode (split2 - split1 + 1) } →
    NautyVerified.Proofs.Refine.CellList.ListOk (fun j => (s.count j).toNat) st.ptn level n →
    PospI s.posp st.ptn level n →
    ∃ s', run P s = some s' ∧ Corr P.m s' (refineNontrivial ctx level split1 split2 st) ∧
      NautyVerified.Proofs.Refine.CellList.ListOk (fun j => (s'.count j).toNat)
        (refineNontrivial ctx level split1 split2 st).ptn level n ∧
      PospI s'.posp (refineNontrivial ctx level split1 split2 st).ptn level n

/-- The bounds `refine` needs after a nontrivial-splitter pass. -/
def BoundsHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {level split1 split2 : Nat} {st : RefineSt n},
    StOk n level st → (∀ i < n, st.ptn[i]! < 2147483648) → level < 2147483648 →
    st.numcells < n → st.hint < n → st.maxpos < n → split1 < split2 → split2 < n →
    let st' := refineNontrivial ctx level split1 split2 st
    StOk n level st' ∧ (∀ i < n, st'.ptn[i]! < 2147483648) ∧ st'.numcells < 2 * n ∧
      st'.hint < n ∧ st'.maxpos < n ∧ st'.longcode < 32768

end NautyVerified.RefineCells
