import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstEndpoint
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo264
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo593
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo887
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1210
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1449
import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstTo1706

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false

run_cmd
  firstShards.finish `first_worklists_eq (colorFuel trimmed (cwFirstStart.toState cwFirstLayout))
    (← `(cwFirstLayout)) (← `(cwFirstStart)) (← `(trimmed)) (← `(firstGraph))
    (← `(firstColorState)) (← `(cw_first_valid)) (← `(cw_first_start))
    `firstTerminal

end NautyVerified.Build.RefineAllocation
