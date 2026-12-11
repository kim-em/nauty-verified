import NautyVerified.Build.SparsePostAllocationTailData

/-! Production stacking and assembly generation for sparse nauty. -/

namespace NautyVerified.Build

open CompCert4Lean Backend

namespace sparseMach

private def stack := Stacking.transf_program config

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
kernel_run checked : stack sparseLinear.cleaned = .OK program

theorem program_eq : Stacking.transf_program config sparseLinear.cleaned = .OK program := checked

end sparseMach

namespace sparseAsm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
kernel_run program_eq : X86.Asmgen.transf_program sparseMach.program = .OK program

end sparseAsm

end NautyVerified.Build
