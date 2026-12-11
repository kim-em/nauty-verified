import NautyVerified.Build.SparseAllocation.RefineSg.Rounds
import NautyVerified.Build.LiveCertificate

namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  let .ok l := analyzeLiveness trimmed | throwError "could not compute liveness"
  Source.addDef ((← getCurrNamespace) ++ `liveTrimmed) (toTypeExpr Liveness) (toExpr l)

run_cmd LiveCertificate.verify `trimmed_liveness_eq trimmed (← `(trimmed)) (← `(liveTrimmed))

end NautyVerified.Build.RefineAllocation
