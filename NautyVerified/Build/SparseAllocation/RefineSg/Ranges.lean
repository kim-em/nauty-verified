import NautyVerified.Build.SparseRangeInit
import NautyVerified.Build.SparseAllocation.RefineSg.Rounds

namespace NautyVerified.Build.RefineAllocation

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  let _ ← SparseRangeInit.verify ⟨.anonymous, ← Lean.getCurrNamespace⟩ rtl types (← `(rtl)) (← `(types))

end NautyVerified.Build.RefineAllocation
