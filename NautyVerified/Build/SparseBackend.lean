import NautyVerified.Build.Backend
import NautyVerified.Build.SparseRTL

namespace NautyVerified.Build

open CompCert4Lean Backend Driver.Compiler

/-- The remaining backend passes for the sparse harness. -/
abbrev finishSparse := finishBackend

/-- A target produced after register allocation and the remaining passes
is the target produced by compiling the linked sparse Csyntax source. -/
theorem sparse_compile_of_live {tp : X86.Asm.program} (h : finishSparse sparseRTL.live = .OK tp) :
    compile Source.sparse.fresh Source.sparse.program = .ok tp :=
  sparse_compile_of_cminor (backend_of_passes sparseCminorSel_eq sparseRTL.generated_eq
    sparseRTL.inlined_eq sparseRTL.renumbered_eq sparseRTL.propagated.pass_eq
    sparseRTL.cpRenumbered_eq sparseRTL.cse.pass_eq sparseRTL.deadcode.pass_eq sparseRTL.live_eq h)

end NautyVerified.Build
