import HexGraphIso.Nauty.Search.Refine

/-!
# The graph's symmetry

`GSymm ctx`: the rows of `ctx`'s graph are symmetric below `n` (the graph is undirected).
The dense nontrivial pass's model (`RefineCells.Dom.symm`) takes it: the assembly counts a
member into a two-element splitter from the member's bit in the splitter's rows. It is
derived from the input graph at the root call (`rowsOf_symm`), never assumed.
-/

namespace NautyVerified.Proofs.Refine

open Hex.GraphIso.Nauty

/-- The graph's rows are symmetric: `w ∈ g[u]` iff `u ∈ g[w]`, for vertices below `n`. -/
def GSymm {n : Nat} (ctx : Ctx n) : Prop :=
  ∀ u w, u < n → w < n → (ctx.g[u]!).mem w = (ctx.g[w]!).mem u

end NautyVerified.Proofs.Refine
