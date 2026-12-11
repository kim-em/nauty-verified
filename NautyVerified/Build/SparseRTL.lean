import NautyVerified.Build.KernelRun
import NautyVerified.Build.SparseSelection

namespace NautyVerified.Build

open Lean Elab Command CompCert4Lean Backend Common.AST Foundation.Numbers.Rocq.Coq
open Driver.Compiler

namespace sparseRTL

instance : ToExpr Registers.reg := inferInstanceAs (ToExpr positive)
instance : ToExpr RTL.node := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for RTL.instruction
instance : ToExpr RTL.code := inferInstanceAs (ToExpr (Lib.Maps.PTree.tree RTL.instruction))
deriving instance ToExpr for RTL.function
instance : ToExpr RTL.fundef := inferInstanceAs (ToExpr (Common.AST.fundef RTL.function))

private def emit (name : Name) (result : Common.Errors.res RTL.program) : CommandElabM Unit := do
  let .OK p := result | throwError "compilation of the sparse harness failed at {name}"
  Source.emitDefs ((← getCurrNamespace) ++ name) `global `defs (Source.nameLookup Source.sparse.names)
    p.prog_defs

private def program (defs : List (ident × globdef RTL.fundef Unit)) : RTL.program :=
  ⟨defs, sparseCminor.prog_public, sparseCminor.prog_main⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

run_cmd emit `generated (RTLgen.transl_program sparseCminorSel)
def generated := program generated.defs
kernel_run generated_eq : RTLgen.transl_program sparseCminorSel = .OK generated

def inline := Inlining.transf_program inlining
run_cmd emit `inlined (inline generated)
def inlined := program inlined.defs
kernel_run inlined_eq : inline generated = .OK inlined

run_cmd emit `renumbered (.OK (Renumber.transf_program inlined))
def renumbered := program renumbered.defs
kernel_run renumbered_eq : Renumber.transf_program inlined = renumbered

run_cmd emit `live (Unusedglob.transform_program renumbered)
def live := program live.defs
kernel_run live_eq : Unusedglob.transform_program renumbered = .OK live

end sparseRTL

end NautyVerified.Build
