import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastEndpoint
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo485
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo1273
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo3758
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo6667
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo9577
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo12365
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.LastTo13477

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
