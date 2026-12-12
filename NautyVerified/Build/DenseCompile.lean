import NautyVerified.Build.Compile
import NautyVerified.Build.BackendToExpr
import NautyVerified.Source.Dense
import CompCert4Lean.Driver.ClightCompiler

namespace NautyVerified.Build

open Lean CompCert4Lean Cfrontend Backend Driver.Compiler

namespace denseCminor

/-- The two compiler passes immediately after simplification of Clight locals. -/
def translate :=
  apply_partial _ _ (Cshmgen.transl_program Source.dense.locals) Cminorgen.transl_program

-- Give each global its own declaration so later passes can check one function at a time.
set_option maxRecDepth 100000 in
run_cmd
  let .OK p := translate | throwError "Cminor generation failed for the dense harness"
  let base ← getCurrNamespace
  Source.emitDefs base `global `defs (Source.nameLookup Source.dense.names) p.prog_defs
  Source.addDef (base ++ `pub) (toTypeExpr (List Common.AST.ident)) (toExpr p.prog_public)
  Source.addDef (base ++ `main) (toTypeExpr Common.AST.ident) (toExpr p.prog_main)

end denseCminor

/-- The Cminor program produced from the linked dense harness. -/
def denseCminor : Cminor.program := ⟨denseCminor.defs, denseCminor.pub, denseCminor.main⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
kernel_rfl denseCminor_eq : denseCminor.translate = .OK denseCminor

/-- A successful backend run on `denseCminor` is a successful compilation of
the original linked Csyntax program with the same assembly result. -/
theorem dense_compile_of_cminor {tp : X86.Asm.program}
    (h : transf_cminor_program config (Prototype.selectionFor config) inlining
      (Allocator.regalloc config .empty) Prototype.enumeration denseCminor = .OK tp) :
    compile Source.dense.fresh Source.dense.program = .ok tp := by
  unfold compile
  rw [transf_c_program_eq_clight2 config (Prototype.selectionFor config) inlining
    (Allocator.regalloc config .empty) Prototype.enumeration _ _ _ _ Source.dense.clight_eq
    (Source.dense.locals_eq config.options config.x86_64ABI config.relocation)]
  unfold transf_clight2_program
  rw [show apply_partial _ _ (Cshmgen.transl_program Source.dense.locals)
    Cminorgen.transl_program = .OK _ from denseCminor_eq]
  simp only [apply_partial, h]

end NautyVerified.Build
