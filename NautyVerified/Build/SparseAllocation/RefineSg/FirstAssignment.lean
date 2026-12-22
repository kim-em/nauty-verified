import NautyVerified.Build.SparseAllocation.RefineSg.ColorStates
import NautyVerified.Build.AssignCertificate

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 50000

run_cmd
  AssignCertificate.verify `first_assign_eq trimmed firstColorState
    (← `(trimmed)) (← `(firstColorState)) (← `(firstColors))

end NautyVerified.Build.RefineAllocation
