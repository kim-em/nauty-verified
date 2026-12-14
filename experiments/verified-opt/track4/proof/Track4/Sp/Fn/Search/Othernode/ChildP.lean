import Track4.Sp.Fn.Search.Firstpath.ChildPure
import Track4.Sp.Fn.Search.SweepOff

/-!
# `othernode0`: the child's sparse node precondition (pure)

Hand-maintained (spOtherA): `sweepOkOff_tc'` and `sparseNodeOk_childOff` are wrappers of
`Sp/Fn/Search/SweepOff.lean` (`Track4SpSweep.sweepOkOff_tc`, `sparseNodeOk_childOff` at the
policy's `childP`).
-/

namespace Track4.Sp.Search.Othernode

open Hex.GraphIso NautyVerified.Spec NautyVerified.Spec.SearchInf
open Hex.GraphIso.Nauty hiding Search
open Track4.Sp.NautyState (Search)

variable {n : Nat}

/-- The target cell of an off-path sweep starts a cell (on `SweepOkOff.1`, as dense). -/
theorem sweepOkOff_tc' {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv : Nat}
    {cell : VSet n} {st : Search n}
    (h : SparseSweepOff₀ G level nc tc cell (some tv) st) : tc = 0 ∨ st.ptn[tc - 1]! ≤ level := by
  obtain ⟨t, s, rfl, -, hok, htarget, hcur, -⟩ := h
  exact Track4SpSweep.sparse_sweep_tc t hok htarget (hcur tv rfl)

/-- **The child of an off-path sweep meets the sparse node precondition** (at the policy's
`child`; HexGraphIso's `child false` is `Same`, `Track4SpSweep.NautyStatics_childP`). -/
theorem sparseNodeOk_childOff {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv : Nat}
    {cell : VSet n} {st : Search n} (hn0 : 0 < n)
    (h : Track4SpSweep.SweepOkOff G level nc tc cell (some tv) st) :
    Track4.Sp.NautyState.sparseNodeOk G false (level + 1) (nc + 1)
      (Track4SpSweep.childP false level tc tv st) :=
  Track4SpSweep.sparseNodeOk_childOff hn0 h

/-- `child false` is `breakout` and `ADDELEMENT(fixedpts, tv)`. -/
theorem child_false_eq (level tc tv : Nat) (st : Search n) :
    ({ Track4.Sp.NautyState.brokenSt level tc tv st with
      fixedpts := (Track4.Sp.NautyState.brokenSt level tc tv st : Search n).fixedpts.insert tv } :
        Search n) = Hex.GraphIso.Nauty.child false level tc tv st := rfl

end Track4.Sp.Search.Othernode
