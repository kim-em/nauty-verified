import NautyVerified.Build.SparseCSEIndex

/-! CSE of the sparse RTL, joined from the per-function certificates in `SparseCSE/`, and
the context of redundancy elimination. -/

namespace NautyVerified.Build.sparseRTL

open CompCert4Lean Backend Common.AST

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

certify_va_stage cse cse config cse_rm cpRenumbered cseCert Source.sparse.names

certify_romem dc_rm config cse
def dc_dm := prog_defmap cse

end NautyVerified.Build.sparseRTL
