import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastBounds
import NautyVerified.Build.SparseAllocation.RefineSg.ColorStates

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  lastShards.endpoint `lastTerminal (colorFuel finalXTL (cwLastStart.toState cwLastLayout))
    (← `(cwLastLayout)) (← `(cwLastStart))
    (← `(finalXTL)) (← `(lastColorState))

end NautyVerified.Build.RefineAllocation
