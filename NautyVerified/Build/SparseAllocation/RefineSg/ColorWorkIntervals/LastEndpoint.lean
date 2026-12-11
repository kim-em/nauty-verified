import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastBounds
import NautyVerified.Build.SparseAllocation.RefineSg.ColorStates

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false

run_cmd
  lastShards.endpoint `lastTerminal (colorFuel finalXTL (cwLastStart.toState cwLastLayout))
    (← `(cwLastLayout)) (← `(cwLastStart))
    (← `(finalXTL)) (← `(lastColorState))

end NautyVerified.Build.RefineAllocation
