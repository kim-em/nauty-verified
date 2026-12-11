import NautyVerified.Build.SparseAllocation.RefineSg.Rounds
import NautyVerified.Build.SparseInsertionCertificate

namespace NautyVerified.Build.RefineAllocation

open Lean Elab Command CompCert4Lean Allocator SparseAllocationCertificate

set_option Elab.async false
set_option maxRecDepth 20000

run_cmd
  let o : Output := ⟨.anonymous, ← getCurrNamespace⟩
  SparseInsertionCertificate.verify {o with path := `insertion_eq} trimmed (setUnion {} firstSpills) 1
    (o.ref `trimmed) (o.ref `finalXTL) (← `(setUnion {} firstSpills))

end NautyVerified.Build.RefineAllocation
