import NautyVerified.Proofs.Sparse.RefineSg.C.Syntax

/-!
# `refine_sg_pure` satisfies its specification

`refineSgPure_satisfies`: the C function `refine_sg_pure` of the linked sparse program
satisfies `RefineSg.funSpecB`, as `RefineCells.refineCells_satisfies` does for
`refine_cells`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Common.ExternalCalls
open NautyVerified NautyVerified.Logic NautyVerified.Source

variable {xi : ExternalCalls}

theorem refineSgPure_satisfies :
    Satisfies xi sge (.Internal sparse.fn.refine_sg_pure) (Sparse.RefineSg.funSpecB sge) := by
  sorry

end NautyVerified.Proofs.RefineSg
