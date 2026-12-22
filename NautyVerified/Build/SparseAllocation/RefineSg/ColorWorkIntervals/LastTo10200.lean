import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastBounds

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 50000

run_cmd
  lastShards.checkTo 10200 cwLastLayout cwLastStart (← `(cwLastLayout)) (← `(cwLastStart))

end NautyVerified.Build.RefineAllocation
