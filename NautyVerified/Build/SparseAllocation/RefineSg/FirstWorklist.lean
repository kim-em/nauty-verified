import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstEndpoint
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo264
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo593
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo887
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1210
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1449

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  firstShards.finish `first_worklists_eq (colorFuel trimmed (cwFirstStart.toState cwFirstLayout))
    (← `(cwFirstLayout)) (← `(cwFirstStart)) (← `(trimmed)) (← `(firstGraph))
    (← `(firstColorState)) (← `(cw_first_valid)) (← `(cw_first_start))
    `firstTerminal

end NautyVerified.Build.RefineAllocation
