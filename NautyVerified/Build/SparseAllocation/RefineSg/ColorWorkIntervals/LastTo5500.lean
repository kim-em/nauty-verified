import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastBounds

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 1000

run_cmd
  lastShards.checkTo 5500 cwLastLayout cwLastStart (← `(cwLastLayout)) (← `(cwLastStart))

end NautyVerified.Build.RefineAllocation
