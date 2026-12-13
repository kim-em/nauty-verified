import NautyVerified.Build.ColorWorkShards
import NautyVerified.Build.SparseAllocation.RefineSg.FirstColorStart

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def firstShards : ColorWorkShards.Plan :=
  .named `firstBoundaries "firstThrough" [300, 600, 900, 1200, 1500, 1800, 1925]

run_cmd firstShards.saveBounds cwFirstLayout cwFirstStart (← `(cwFirstStart))

end NautyVerified.Build.RefineAllocation
