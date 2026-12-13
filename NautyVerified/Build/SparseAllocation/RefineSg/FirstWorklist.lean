import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstEndpoint
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo300
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo600
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo900
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1200
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1500
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1800
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1925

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
