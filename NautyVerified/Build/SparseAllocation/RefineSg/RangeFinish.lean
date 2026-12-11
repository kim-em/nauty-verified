import NautyVerified.Build.SparseAllocation.RefineSg.RangeData

namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Allocator AllocationRanges

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

-- The worklist updates parents and entries. The final parameter merge preserves the entries.
run_cmd
  let .ok state := solveRanges initial | throwError "live-range worklist failed"
  Source.addDef ((← getCurrNamespace) ++ `worklistParents) (toTypeExpr (Array Nat)) (toExpr state.parents)

def worklistResult : RangeState :=
  { variables := initial.variables, parents := worklistParents, entries := splitRanges.entries }

private def finish := finishRanges rtl types (fun i => nodeIndex[i]?)

kernel_run finished_ranges using array_get_eq, array_set_eq, array_fold_eq :
  finish worklistResult = .ok (splitRanges, splitParams, splitInstructions)

theorem finish_at_worklist :
    finishRanges rtl types (treeLookup rtl) worklistResult = .ok (splitRanges, splitParams, splitInstructions) :=
  (congrArg (fun lookup => finishRanges rtl types lookup worklistResult) lookup_eq).trans finished_ranges

end NautyVerified.Build.RefineAllocation
