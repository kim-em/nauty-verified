import NautyVerified.Build.SparseAllocationInputs
import NautyVerified.Build.Snapshot.Sparse.RefineSg

/-! Register allocation for the fixed sparse `refine_sg` function. -/

namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Backend Common.AST Common.Errors Lib.Maps Foundation.Numbers.Rocq.Coq

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

prepare_sparse_allocation for refine_sg

abbrev regTypes := typeMap
abbrev typeFunction := SparseAllocationCertificate.typeFunction

end NautyVerified.Build.RefineAllocation
