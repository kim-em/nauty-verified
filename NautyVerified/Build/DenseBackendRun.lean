import NautyVerified.Build.DenseBackend
import NautyVerified.Build.DenseAllocationProgram
import NautyVerified.Build.DensePostAllocationFront
import NautyVerified.Build.DensePostAllocationTail

namespace NautyVerified.Build

open CompCert4Lean Backend

/-- Every backend pass succeeds on the retained dense RTL. -/
theorem dense_backend_eq : finishDense denseRTL.live = .OK denseAsm.program := by
  simp only [finishDense, finishBackend, denseLTL.allocation_eq, Driver.Compiler.apply_total, Driver.Compiler.apply_partial,
    denseLTL.tunneled_eq, denseLinear.linearized_eq, denseLinear.cleaned_eq,
    denseMach.program_eq, denseAsm.program_eq]

/-- Compiling the linked dense Csyntax program returns this fixed x86-64 assembly program. -/
theorem dense_compile_eq :
    compile Source.dense.fresh Source.dense.program = .ok denseAsm.program :=
  dense_compile_of_live dense_backend_eq

end NautyVerified.Build
