import NautyVerified.Build.SparseAllocation.RefineSg.Rounds
import NautyVerified.Build.SparseInsertionCertificate

namespace NautyVerified.Build.RefineAllocation

open Lean Elab Command CompCert4Lean Allocator SparseAllocationCertificate

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  let o : Output := ⟨.anonymous, ← getCurrNamespace⟩
  SparseInsertionCertificate.verify {o with path := `insertion_eq} trimmed (setUnion {} firstSpills) 1
    (o.ref `trimmed) (o.ref `finalXTL) (← `(setUnion {} firstSpills))

end NautyVerified.Build.RefineAllocation
