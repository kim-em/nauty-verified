import NautyVerified.Build.DenseDeadcodeIndex

/-! The retained dense RTL: redundancy elimination, joined from the per-function
certificates in `DenseDeadcode/`, then Unusedglob. The earlier passes are in
`DenseRTLFront.lean`, `DenseConstprop.lean` and `DenseCSE.lean`. -/

namespace NautyVerified.Build.denseRTL

open CompCert4Lean Backend Common.AST

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

certify_va_stage deadcode deadcode config dc_rm cse dcCert Source.dense.names

run_cmd emit `live (Unusedglob.transform_program deadcode)
def live := program live.defs
kernel_run live_eq : Unusedglob.transform_program deadcode = .OK live

end NautyVerified.Build.denseRTL
