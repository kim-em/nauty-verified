import NautyVerified.Build.SparseAllocation.RefineSg.Rounds
import NautyVerified.Build.LiveCertificate

namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  let .ok l := analyzeLiveness finalXTL | throwError "could not compute liveness"
  Source.addDef ((← getCurrNamespace) ++ `liveFinal) (toTypeExpr Liveness) (toExpr l)

run_cmd LiveCertificate.verify `final_liveness_eq finalXTL (← `(finalXTL)) (← `(liveFinal))

end NautyVerified.Build.RefineAllocation
