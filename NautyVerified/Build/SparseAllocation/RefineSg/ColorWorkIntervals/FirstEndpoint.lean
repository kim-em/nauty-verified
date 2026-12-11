import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstBounds
import NautyVerified.Build.SparseAllocation.RefineSg.ColorStates

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false

run_cmd
  firstShards.endpoint `firstTerminal (colorFuel trimmed (cwFirstStart.toState cwFirstLayout))
    (← `(cwFirstLayout)) (← `(cwFirstStart))
    (← `(trimmed)) (← `(firstColorState))

end NautyVerified.Build.RefineAllocation
