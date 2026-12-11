import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastBounds

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  lastShards.checkTo 12300 cwLastLayout cwLastStart (← `(cwLastLayout)) (← `(cwLastStart))

end NautyVerified.Build.RefineAllocation
