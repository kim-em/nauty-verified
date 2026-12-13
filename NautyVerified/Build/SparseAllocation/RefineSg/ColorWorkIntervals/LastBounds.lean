import NautyVerified.Build.ColorWorkShards
import NautyVerified.Build.SparseAllocation.RefineSg.LastColorStart

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def lastShards : ColorWorkShards.Plan :=
  .named `lastBoundaries "lastThrough" [418, 1097, 3237, 5745, 8251, 10654, 11612]

run_cmd lastShards.saveBounds cwLastLayout cwLastStart (← `(cwLastStart))

end NautyVerified.Build.RefineAllocation
