import NautyVerified.Build.SparsePostAllocationFrontData

/-! Concrete Mach and x86-64 assembly programs for the sparse backend. -/

namespace NautyVerified.Build

open Lean Elab Command CompCert4Lean Backend Common.AST

namespace sparseMach

run_cmd
  let .OK p := Stacking.transf_program config sparseLinear.cleaned
    | throwError "stacking failed on the cleaned sparse Linear program"
  Source.emitDefs (← getCurrNamespace) `global `defs
    (Source.nameLookup Source.sparse.names) p.prog_defs

def program : Mach.program :=
  ⟨defs, sparseLinear.cleaned.prog_public, sparseLinear.cleaned.prog_main⟩

end sparseMach

namespace sparseAsm

run_cmd
  let .OK p := X86.Asmgen.transf_program sparseMach.program
    | throwError "assembly generation failed on the sparse Mach program"
  Source.emitDefs (← getCurrNamespace) `global `defs
    (Source.nameLookup Source.sparse.names) p.prog_defs

def program : X86.Asm.program :=
  ⟨defs, sparseMach.program.prog_public, sparseMach.program.prog_main⟩

end sparseAsm

end NautyVerified.Build
