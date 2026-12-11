import NautyVerified.Build.SparseAllocationCertificate
import NautyVerified.Build.ColoringResult
import NautyVerified.Build.SparseAllocation.RefineSg.FirstAssignment
import NautyVerified.Build.SparseAllocation.RefineSg.FirstWorklist
import NautyVerified.Build.SparseAllocation.RefineSg.Graphs
import NautyVerified.Build.SparseAllocation.RefineSg.LastAssignment
import NautyVerified.Build.SparseAllocation.RefineSg.LastWorklist
import NautyVerified.Build.SparseAllocation.RefineSg.RangeSolver
import NautyVerified.Build.SparseAllocation.RefineSg.FirstLiveness
import NautyVerified.Build.SparseAllocation.RefineSg.Insertion
import NautyVerified.Build.SparseAllocation.RefineSg.LastLiveness
import NautyVerified.Build.SparseAllocation.RefineSg.Liveness
import NautyVerified.Build.SparseAllocation.RefineSg.Validation
import NautyVerified.Build.SparseAllocation.RefineSg.XTL

namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Allocator Backend AllocationRounds

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

kernel_rfl spill_count : firstSpills.size = 17

/-- Coloring the function after dead-code elimination, before spill insertion. -/
theorem first_colors_eq : findColoring config .empty trimmed liveTrimmed = .ok firstColors :=
  coloring_of_passes trimmed liveTrimmed firstGraph firstColorState firstColors
    first_graph_eq first_worklists_eq first_assign_eq

/-- Coloring the function after the allocator has inserted spills. -/
theorem last_colors_eq : findColoring config .empty finalXTL liveFinal = .ok finalColors :=
  coloring_of_passes finalXTL liveFinal lastGraph lastColorState finalColors
    last_graph_eq last_worklists_eq last_assign_eq

certify_sparse_allocation from_prepared refine_sg using
  | built => xtl_of_ranges range_split_eq
  | cleaned => clean_eq
  | round1.colored => SparseColorCertificate.color_of_liveness _ _ _ trimmed_liveness_eq first_colors_eq
  | round2.prepared => insertion_eq
  | round2.colored => SparseColorCertificate.color_of_liveness _ _ _ final_liveness_eq last_colors_eq

-- Keep the earlier statements available to callers using their named hypotheses.
section
set_option linter.unusedVariables false

theorem regalloc_of_stages
    (hr : splitLiveRanges rtl types = .ok (splitRanges, splitParams, splitInstructions))
    (hc₁ : findColoring config .empty trimmed liveTrimmed = .ok firstColors)
    (hc₂ : findColoring config .empty finalXTL liveFinal = .ok finalColors) :
    regalloc config .empty rtl = .OK allocated :=
  regalloc_eq

theorem transf_of_stages
    (hr : splitLiveRanges rtl types = .ok (splitRanges, splitParams, splitInstructions))
    (hc₁ : findColoring config .empty trimmed liveTrimmed = .ok firstColors)
    (hc₂ : findColoring config .empty finalXTL liveFinal = .ok finalColors) :
    Allocation.transf_function config (regalloc config .empty) rtl = .OK allocated :=
  transf_eq

end

end NautyVerified.Build.RefineAllocation

namespace NautyVerified.Build.SparseAllocations.refine_sg

export RefineAllocation (rtl types allocated rtl_eq regalloc_eq validator_accepts transf_eq)

end NautyVerified.Build.SparseAllocations.refine_sg
