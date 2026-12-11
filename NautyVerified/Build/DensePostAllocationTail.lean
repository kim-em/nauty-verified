import NautyVerified.Build.DensePostAllocationTailData

/-! Production stacking and assembly generation for dense nauty. -/

namespace NautyVerified.Build

open CompCert4Lean Backend

namespace denseMach

private def stack := Stacking.transf_program config

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
kernel_run checked : stack denseLinear.cleaned = .OK program

theorem program_eq : Stacking.transf_program config denseLinear.cleaned = .OK program := checked

end denseMach

namespace denseAsm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
kernel_run program_eq : X86.Asmgen.transf_program denseMach.program = .OK program

end denseAsm

end NautyVerified.Build
