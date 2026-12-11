import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstBounds

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  firstShards.checkTo 1210 cwFirstLayout cwFirstStart (← `(cwFirstLayout)) (← `(cwFirstStart))

end NautyVerified.Build.RefineAllocation
