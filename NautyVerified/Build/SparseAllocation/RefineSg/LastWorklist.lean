import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastEndpoint
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo418
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo1097
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo3237
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo5745
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo8251
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo10654
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo11612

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
