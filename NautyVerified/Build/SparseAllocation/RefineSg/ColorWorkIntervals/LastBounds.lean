import NautyVerified.Build.ColorWorkShards
import NautyVerified.Build.SparseAllocation.RefineSg.LastColorStart

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def lastShards : ColorWorkShards.Plan :=
  .named `lastBoundaries "lastThrough" [485, 1273, 3758, 6667, 9577, 12365, 13477]

run_cmd lastShards.saveBounds cwLastLayout cwLastStart (← `(cwLastStart))

end NautyVerified.Build.RefineAllocation
