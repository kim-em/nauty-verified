import Track4.Sp.Lib.NautyStateSpec
import Track4.Sp.Lib.Memset
import Track4.Lib.SparseDispatch

/-!
# The refinement contract's pieces in the sparse image (model layer, hand-maintained)

Not a port of `Lib/Refine.lean`: the sparse refinement contract `RefineSgC` (and its memory
`RefineMemS`, `SRefinePre`) is `Lib/SparseDispatch.lean`'s, stated with the dense module's
image-independent pieces `StackArgs`, `SetAt`, `RefinePre`, `initSt`. Porting `Lib/Refine.lean`
would duplicate those as different constants, so this module re-exports them into
`Track4.Sp.RefineC` instead (`open Track4.Sp.RefineC` in a ported file then resolves to the
constants the contracts use). The dense `RefineMem`/`RefineContract` have no sparse copies: use
`RefineMemS`/`RefineSgC` (whose memory takes `lab ptn active numcells` rather than an
`initSt`, and the graph as `SgAt sg L G`).
-/

namespace Track4.Sp.RefineC

export Track4.RefineC (SetAt StackArgs RefinePre initSt)
export Track4.SparseDispatch (RefineMemS SRefinePre RefineSgC)

end Track4.Sp.RefineC
