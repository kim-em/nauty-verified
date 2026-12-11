import NautyVerified.Build.DensePostAllocationFrontData

/-! Concrete Mach and x86-64 assembly programs for the dense backend. -/

namespace NautyVerified.Build

open Lean Elab Command CompCert4Lean Backend Common.AST

namespace denseMach

run_cmd
  let .OK p := Stacking.transf_program config denseLinear.cleaned
    | throwError "stacking failed on the cleaned dense Linear program"
  Source.emitDefs (← getCurrNamespace) `global `defs
    (Source.nameLookup Source.dense.names) p.prog_defs

def program : Mach.program :=
  ⟨defs, denseLinear.cleaned.prog_public, denseLinear.cleaned.prog_main⟩

end denseMach

namespace denseAsm

run_cmd
  let .OK p := X86.Asmgen.transf_program denseMach.program
    | throwError "assembly generation failed on the dense Mach program"
  Source.emitDefs (← getCurrNamespace) `global `defs
    (Source.nameLookup Source.dense.names) p.prog_defs

def program : X86.Asm.program :=
  ⟨defs, denseMach.program.prog_public, denseMach.program.prog_main⟩

end denseAsm

end NautyVerified.Build
