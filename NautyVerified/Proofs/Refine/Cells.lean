import NautyVerified.Proofs.Refine.CellsCall
import NautyVerified.Proofs.Refine.Fn
import NautyVerified.Proofs.Refine.TrivialCall
import NautyVerified.Proofs.RefineCells.Hex

/-!
# `refine` with its outlined passes

`wp_nontrivial`: the nontrivial-splitter pass, from `refine_cells`'s
specification and the model's facts `run_refineNontrivial` and
`refineNontrivial_bounds`. `refineFn_refine'`: `refine` is a refinement
procedure for any number of words per set.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.ExternalCalls CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Source

variable {xi : ExternalCalls}

-- WIP: stands in for `RefineCells.refineCells_satisfies` until it lands.
theorem refineCells_satisfies_wip :
    Satisfies xi ge (.Internal dense.fn.refine_cells) (RefineCells.funSpec ge) := sorry

/-- `refine`'s pass for a nontrivial splitting cell is HexGraphIso's `refineNontrivial`. -/
theorem wp_nontrivial : NontrivialPass xi :=
  wp_nontrivial_of refineCells_satisfies_wip RefineCells.run_refineNontrivial
    RefineCells.refineNontrivial_bounds

/-- `refine` is a refinement procedure for any number of words per set. -/
theorem refineFn_refine' (M : Nat) : RefineFn xi M (.Vptr Block.refine Ptrofs.zero) :=
  refineFn_refine wp_trivial wp_nontrivial M

end NautyVerified.Proofs.Refine
