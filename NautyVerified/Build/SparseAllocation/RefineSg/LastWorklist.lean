import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastEndpoint
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo400
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo1050
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo3100
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo5500
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo7900
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo10200
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo12300
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo13137

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  lastShards.finish `last_worklists_eq (colorFuel finalXTL (cwLastStart.toState cwLastLayout))
    (← `(cwLastLayout)) (← `(cwLastStart)) (← `(finalXTL)) (← `(lastGraph))
    (← `(lastColorState)) (← `(cw_last_valid)) (← `(cw_last_start))
    `lastTerminal

end NautyVerified.Build.RefineAllocation
