import NautyVerified.Proofs.RefineTrivial.Model
import NautyVerified.Spec.Setwords
import HexGraphIso.Nauty.Spec.Equivariance
import NautyVerified.Proofs.Refine.CellList
import NautyVerified.Proofs.RefineCells.Posp

/-!
# The model's state against HexGraphIso's refinement state

`Corr M s st`: the model state `s` (`RefineTrivial.St`) holds HexGraphIso's refinement
state `st` on `n` vertices with `M` words per set: `lab` and `ptn` below `n`, the active
set, and the scalars (`maxpos`, which the pass neither reads nor writes, is not part of
the model).

`RunHex` is the pure fact `refine`'s proof takes about the model and `refineTrivial`;
`Proofs/RefineTrivial/HexList.lean` proves it (`run_refineTrivial`), for the list walk on
a valid list (`Refine/CellList.lean`).
-/

namespace NautyVerified.RefineTrivial

open NautyVerified.Spec Hex.GraphIso.Nauty

/-- The list a `count` array holds. -/
abbrev cvOf (count : Nat → Int) : Nat → Nat := fun j => (count j).toNat

/-- The model state `s` holds the refinement state `st`. -/
structure Corr {n : Nat} (M : Nat) (s : St) (st : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < n, s.ptn i = (st.ptn[i]! : Int)
  active : SetRep s.active M st.active
  numcells : s.numcells = st.numcells
  hint : s.hint = st.hint
  longcode : s.longcode = st.longcode

/-- On the state of a singleton-splitter pass for the position `split1 < n` (the pass reads
only `lab[split1]`, so that `split1` is a singleton cell is not needed), with the code
below `2^15` (it is a `MASH` result), fewer than `n` cells, `count` holding the list of
cells of `st` and `posp` each cell's end (`RefineCells.PospI`), the model runs, leaves the
state of `refineTrivial`, leaves in `count` the list of cells of the new partition, and in
`posp` each of its cells' ends. `0 < n` follows from `split1 < n`. -/
def RunHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {level split1 : Nat} {st : RefineSt n} {P : Par} {s : St},
    P.n = n → P.level = (level : Int) → P.split1 = split1 → 64 * P.m < 2 ^ 31 → n < 2 ^ 30 →
    (∀ v < n, SetRep (fun k => P.g (v * P.m + k)) P.m ctx.g[v]!) →
    StOk n level st → st.numcells < n → split1 < n → st.longcode < 32768 →
    Corr P.m s st →
    NautyVerified.Proofs.Refine.CellList.ListOk (cvOf s.count) st.ptn level n →
    NautyVerified.RefineCells.PospI s.posp st.ptn level n →
    ∃ s', run P s = some s' ∧ Corr P.m s' (refineTrivial ctx level split1 st) ∧
      NautyVerified.Proofs.Refine.CellList.ListOk (cvOf s'.count)
        (refineTrivial ctx level split1 st).ptn level n ∧
      NautyVerified.RefineCells.PospI s'.posp (refineTrivial ctx level split1 st).ptn level n

end NautyVerified.RefineTrivial
