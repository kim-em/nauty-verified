import NautyVerified.Build.Compile
import NautyVerified.Source.Sparse
import CompCert4Lean.Driver.ClightCompiler

namespace NautyVerified.Build

open Lean CompCert4Lean Cfrontend Backend Driver.Compiler

namespace sparseCminor

deriving instance ToExpr for Lib.Integers.comparison
deriving instance ToExpr for Cminor.constant
deriving instance ToExpr for Cminor.unary_operation
deriving instance ToExpr for Cminor.binary_operation
deriving instance ToExpr for Cminor.expr
instance : ToExpr Cminor.label := inferInstanceAs (ToExpr Common.AST.ident)
deriving instance ToExpr for Cminor.stmt
deriving instance ToExpr for Cminor.function
deriving instance ToExpr for Common.AST.fundef
instance : ToExpr Cminor.fundef := inferInstanceAs (ToExpr (Common.AST.fundef Cminor.function))

/-- The two compiler passes immediately after simplification of Clight locals. -/
def translate :=
  apply_partial _ _ (Cshmgen.transl_program Source.sparse.locals) Cminorgen.transl_program

-- Give each global its own declaration so later passes can check one function at a time.
set_option maxRecDepth 100000 in
run_cmd
  let .OK p := translate | throwError "Cminor generation failed for the sparse harness"
  let base ← getCurrNamespace
  Source.emitDefs base `global `defs (Source.nameLookup Source.sparse.names) p.prog_defs
  Source.addDef (base ++ `pub) (toTypeExpr (List Common.AST.ident)) (toExpr p.prog_public)
  Source.addDef (base ++ `main) (toTypeExpr Common.AST.ident) (toExpr p.prog_main)

end sparseCminor

/-- The Cminor program produced from the linked sparse harness. -/
def sparseCminor : Cminor.program := ⟨sparseCminor.defs, sparseCminor.pub, sparseCminor.main⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
kernel_rfl sparseCminor_eq : sparseCminor.translate = .OK sparseCminor

/-- A successful backend run on `sparseCminor` is a successful compilation of
the original linked Csyntax program with the same assembly result. -/
theorem sparse_compile_of_cminor {tp : X86.Asm.program}
    (h : transf_cminor_program config (Prototype.selectionFor config) inlining
      (Allocator.regalloc config .empty) Prototype.enumeration sparseCminor = .OK tp) :
    compile Source.sparse.fresh Source.sparse.program = .ok tp := by
  unfold compile
  rw [transf_c_program_eq_clight2 config (Prototype.selectionFor config) inlining
    (Allocator.regalloc config .empty) Prototype.enumeration _ _ _ _ Source.sparse.clight_eq
    (Source.sparse.locals_eq config.options config.x86_64ABI config.relocation)]
  unfold transf_clight2_program
  rw [show apply_partial _ _ (Cshmgen.transl_program Source.sparse.locals)
    Cminorgen.transl_program = .OK _ from sparseCminor_eq]
  simp only [apply_partial, h]

end NautyVerified.Build
