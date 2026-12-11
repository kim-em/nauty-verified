import NautyVerified.Build.SparseAllocation.RefineSg.Rounds
import NautyVerified.Build.SparseCleanCertificate

namespace NautyVerified.Build.RefineAllocation

open Lean Elab Command SparseAllocationCertificate

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  let o : Output := ⟨.anonymous, ← getCurrNamespace⟩
  SparseCleanCertificate.verify {o with path := `clean_eq} xtl (o.ref `xtl) (o.ref `trimmed) (o.ref `deadCount)

end NautyVerified.Build.RefineAllocation
