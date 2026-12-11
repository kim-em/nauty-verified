import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstBounds
import NautyVerified.Build.SparseAllocation.RefineSg.ColorStates

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  firstShards.endpoint `firstTerminal (colorFuel trimmed (cwFirstStart.toState cwFirstLayout))
    (← `(cwFirstLayout)) (← `(cwFirstStart))
    (← `(trimmed)) (← `(firstColorState))

end NautyVerified.Build.RefineAllocation
