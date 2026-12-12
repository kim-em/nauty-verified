import NautyVerified.Build.DenseCSEIndex

/-! CSE of the dense RTL, joined from the per-function certificates in `DenseCSE/`, and
the context of redundancy elimination. -/

namespace NautyVerified.Build.denseRTL

open CompCert4Lean Backend Common.AST

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

certify_va_stage cse cse config cse_rm cpRenumbered cseCert Source.dense.names

certify_romem dc_rm config cse
def dc_dm := prog_defmap cse

end NautyVerified.Build.denseRTL
