import NautyVerified.Build.SparseAllocation.RefineSg.ColorStates
import NautyVerified.Build.AssignCertificate

namespace NautyVerified.Build.RefineAllocation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  AssignCertificate.verify `last_assign_eq finalXTL lastColorState
    (← `(finalXTL)) (← `(lastColorState)) (← `(finalColors))

end NautyVerified.Build.RefineAllocation
