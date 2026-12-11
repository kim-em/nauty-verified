import NautyVerified.Build.SparseBackend
import NautyVerified.Build.SparseAllocationProgram
import NautyVerified.Build.SparsePostAllocationFront
import NautyVerified.Build.SparsePostAllocationTail

namespace NautyVerified.Build

open CompCert4Lean Backend

/-- Every backend pass succeeds on the retained sparse RTL. -/
theorem sparse_backend_eq : finishSparse sparseRTL.live = .OK sparseAsm.program := by
  simp only [finishSparse, finishBackend, sparseLTL.allocation_eq, Driver.Compiler.apply_total, Driver.Compiler.apply_partial,
    sparseLTL.tunneled_eq, sparseLinear.linearized_eq, sparseLinear.cleaned_eq,
    sparseMach.program_eq, sparseAsm.program_eq]

/-- Compiling the linked sparse Csyntax program returns this fixed x86-64 assembly program. -/
theorem sparse_compile_eq :
    compile Source.sparse.fresh Source.sparse.program = .ok sparseAsm.program :=
  sparse_compile_of_live sparse_backend_eq

end NautyVerified.Build
