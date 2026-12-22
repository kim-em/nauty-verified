import NautyVerified.Build.ColorWorkShards
import NautyVerified.Build.SparseAllocation.RefineSg.FirstColorStart

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false

def firstShards : ColorWorkShards.Plan :=
  .named `firstBoundaries "firstThrough" [264, 593, 887, 1210, 1449, 1706]

run_cmd firstShards.saveBounds cwFirstLayout cwFirstStart (← `(cwFirstStart))

end NautyVerified.Build.RefineAllocation
