import NautyVerified.Build.SparseAllocation.RefineSg.ColorWorkIntervals.FirstBounds

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false

run_cmd
  firstShards.checkTo 1449 cwFirstLayout cwFirstStart (← `(cwFirstLayout)) (← `(cwFirstStart))

end NautyVerified.Build.RefineAllocation
