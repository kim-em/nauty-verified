import ExternalTarget
import CompCert4Lean.Driver.ClightCompiler

namespace NautyVerified.Hybrid

open CompCert4Lean Cfrontend Common.AST

/-- When compiling the externalized Clight callers yields the fixed target,
    the CompCert simulation applies with the proved Kraken provider. -/
theorem external_backward_of_compile (oracle : MachineState → UInt64)
    (compiled : compileExternal = .OK externalTarget) :
    Common.Smallstep.backward_simulation (Clight.semantics2 (hybridCalls oracle) externalSource)
      (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget) :=
  Driver.Compiler.transf_clight2_program_correct _ _ _ _ _ _ _ _ compiled

end NautyVerified.Hybrid
