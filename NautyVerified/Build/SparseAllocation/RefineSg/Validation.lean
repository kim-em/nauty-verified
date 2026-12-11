import NautyVerified.Build.SparseAllocation.RefineSg.Input
import NautyVerified.Build.SparseAllocationValidation

namespace NautyVerified.Build.RefineAllocation

open CompCert4Lean Backend SparseAllocationCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd verifyValidator ⟨.anonymous, ← Lean.getCurrNamespace⟩ ⟨rtl, typeMap, allocated⟩

theorem transf_of_regalloc (h : Allocator.regalloc config .empty rtl = .OK allocated) :
    Allocation.transf_function config (Allocator.regalloc config .empty) rtl = .OK allocated :=
  fromOracle _ _ _ _ types_eq h validator_accepts

end NautyVerified.Build.RefineAllocation
