import Track4.Sp.Fn.RefineSg.PickA

/-!
# `refine_sg`'s splitter choice in the sparse program (`SegPick`)

Directives 335 to the finish (692), the trivial pass (770) or the nontrivial pass (443):
`pk_head` on `refineSgProg`, moved to `sparseProg` by `xfer`.
-/

namespace Track4.Sp.Fn.RefineSg

open Track4.Sparse

/-- **`SegPick`**: the loop head's splitter choice in the sparse program. -/
theorem segPick : SegPick := by
  intro t P st V s hF hH
  exact xfer (PickOut t P st) 335 (by omega) s fun {_} hA => pk_head t P st V s hA hF hH

end Track4.Sp.Fn.RefineSg
