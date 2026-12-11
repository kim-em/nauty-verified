import NautyVerified.Build.DenseRTL
import NautyVerified.Build.SparseAllocationCertificate

/-! Per-function certificates for the dense program's production register allocator. -/

namespace NautyVerified.Build.DenseAllocationCertificate

open Lean Elab Command SparseAllocationCertificate

private def inputSource : InputSource :=
  ⟨denseRTL.live, Source.nameLookup Source.dense.names, `NautyVerified.Build.denseRTL.live.global⟩

/-- Certify a dense RTL global under the given certificate namespace. -/
elab "certify_dense_allocation " output:ident " for " fn:ident : command => do
  verifyStaged ⟨output.getId, ← getCurrNamespace⟩ fn inputSource

macro "certify_dense_allocation " fn:ident " as " output:ident : command =>
  `(set_option Elab.async false in
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 32000000 in
    certify_dense_allocation $output for $fn)

macro "certify_dense_allocation " fn:ident : command =>
  `(certify_dense_allocation $fn as $fn)

end NautyVerified.Build.DenseAllocationCertificate
