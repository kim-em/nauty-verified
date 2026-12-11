import NautyVerified.Build.ColorWorkShards
import NautyVerified.Build.SparseAllocation.RefineSg.LastColorStart

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false

def lastShards : ColorWorkShards.Plan :=
  .named `lastBoundaries "lastThrough" [400, 1050, 3100, 5500, 7900, 10200, 12300, 13137]

run_cmd lastShards.saveBounds cwLastLayout cwLastStart (← `(cwLastStart))

end NautyVerified.Build.RefineAllocation
