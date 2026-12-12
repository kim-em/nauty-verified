import NautyVerified.Build.DenseRTL
import NautyVerified.Build.Backend

namespace NautyVerified.Build

open CompCert4Lean

/-- The remaining passes for the dense harness use the same configuration. -/
abbrev finishDense := finishBackend

/-- The assembly produced from the retained dense RTL is the result of
compiling the linked dense Csyntax source. -/
theorem dense_compile_of_live {tp : X86.Asm.program} (h : finishDense denseRTL.live = .OK tp) :
    compile Source.dense.fresh Source.dense.program = .ok tp :=
  dense_compile_of_cminor (backend_of_passes denseCminorSel_eq denseRTL.generated_eq
    denseRTL.inlined_eq denseRTL.renumbered_eq denseRTL.propagated.pass_eq
    denseRTL.cpRenumbered_eq denseRTL.cse.pass_eq denseRTL.deadcode.pass_eq denseRTL.live_eq h)

end NautyVerified.Build
