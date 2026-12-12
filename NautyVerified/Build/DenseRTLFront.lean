import NautyVerified.Build.DenseSelection
import NautyVerified.Build.KernelRun
import NautyVerified.Build.PassCert.Stage

namespace NautyVerified.Build

open Lean Elab Command CompCert4Lean Backend Common.AST Foundation.Numbers.Rocq.Coq
open Driver.Compiler

/-! The dense RTL up to the first Renumber. `DenseRTL.lean` continues with constant
propagation, CSE, redundancy elimination and Unusedglob. -/

namespace denseRTL

def emit (name : Name) (result : Common.Errors.res RTL.program) : CommandElabM Unit := do
  let .OK p := result | throwError "compilation of the dense harness failed at {name}"
  Source.emitDefs ((← getCurrNamespace) ++ name) `global `defs (Source.nameLookup Source.dense.names)
    p.prog_defs

def program (defs : List (ident × globdef RTL.fundef Unit)) : RTL.program :=
  ⟨defs, denseCminor.prog_public, denseCminor.prog_main⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

run_cmd emit `generated (RTLgen.transl_program denseCminorSel)
def generated := program generated.defs
kernel_run generated_eq : RTLgen.transl_program denseCminorSel = .OK generated

def inline := Inlining.transf_program inlining
run_cmd emit `inlined (inline generated)
def inlined := program inlined.defs
kernel_run inlined_eq : inline generated = .OK inlined

run_cmd emit `renumbered (.OK (Renumber.transf_program inlined))
def renumbered := program renumbered.defs
kernel_run renumbered_eq : Renumber.transf_program inlined = renumbered

-- The context of constant propagation, read by `DenseConstprop/<Fn>.lean`.
certify_romem cp_rm config renumbered
def cp_dm := prog_defmap renumbered

end denseRTL

end NautyVerified.Build
