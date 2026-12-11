import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastBounds

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false

run_cmd
  lastShards.checkTo 13137 cwLastLayout cwLastStart (← `(cwLastLayout)) (← `(cwLastStart))

end NautyVerified.Build.RefineAllocation
