import NautyVerified.Build.SparseRangeCertificate
import NautyVerified.Build.SparseAllocation.RefineSg.RangeFinish

namespace NautyVerified.Build.RefineAllocation

open CompCert4Lean Allocator AllocationRanges

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 32000000

run_cmd
  SparseRangeCertificate.verifyWorklist `worklist_eq initial (← `(initial)) (← `(worklistResult))

/-- Production live-range splitting on the RTL of sparse `refine_sg`. -/
theorem range_split_eq :
    splitLiveRanges rtl types = .ok (splitRanges, splitParams, splitInstructions) :=
  SparseRangeCertificate.of_work _ _ _ _ _ initial_eq worklist_eq finish_at_worklist

end NautyVerified.Build.RefineAllocation
