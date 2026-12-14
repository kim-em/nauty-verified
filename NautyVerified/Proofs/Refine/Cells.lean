import NautyVerified.Proofs.Refine.CellsCall
import NautyVerified.Proofs.Refine.Fn
import NautyVerified.Proofs.Refine.Wrapper
import NautyVerified.Proofs.Refine.TrivCall
import NautyVerified.Proofs.RefineCells.Hex
import NautyVerified.Proofs.RefineCells.HexList
import NautyVerified.Proofs.RefineCells.Satisfies

/-!
# `refine` with its outlined passes

`wp_nontrivial`: the nontrivial-splitter pass, from `refine_cells`'s
specification (`refineCells_satisfies`) and the model's facts `run_refineNontrivial` and
`refineNontrivial_bounds`; the trivial-splitter pass `wp_trivial` is
`Refine/TrivialList.lean`'s. `refineFn_refine'`: `refine` is a refinement
procedure for any number of words per set, given `RefineCoreOk` (`Refine/Wrapper.lean`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.ExternalCalls CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Source

variable {xi : ExternalCalls}

/-- `refine`'s pass for a nontrivial splitting cell is HexGraphIso's `refineNontrivial`. -/
theorem wp_nontrivial : NontrivialPass xi :=
  wp_nontrivial_of NautyVerified.Proofs.RefineCells.refineCells_satisfies RefineCells.run_refineNontrivial
    RefineCells.refineNontrivial_bounds

/-- `refine` is a refinement procedure for any number of words per set (the wrapper around
`refine_core`, given `RefineCoreOk`). -/
theorem refineFn_refine' [RefineCoreOk] (M : Nat) : RefineFn xi M (.Vptr Block.refine Ptrofs.zero) :=
  refineFn_refine refine_satisfies M

end NautyVerified.Proofs.Refine
