import NautyVerified.Build.AssignSort
import NautyVerified.Build.GlobalPass
import NautyVerified.Build.KernelRun
import NautyVerified.Build.SparsePostAllocationFrontEnumeration

/-! Kernel-checked linearization of the retained globals in an LTL program. -/

namespace NautyVerified.Build.LinearizationProgram

open Lean Elab Command CompCert4Lean Backend Common.AST

private abbrev linearize := Linearize.transf_fundef false SparseBlockEnumeration.enumerate
private def linearizeGlobal := GlobalPass.one (V := Unit) linearize

/-- Check one function at a time so the kernel can release its traversal and
sorting data before checking the next function. -/
def certifyDefs (ltl : LTL.program) (nameOf : ident → Name) (input output : Name) :
    CommandElabM Unit := do
  let mut proof ← `((rfl : GlobalPass.defs (V := Unit) linearize [] = .OK []))
  for (i, g) in ltl.prog_defs.reverse do
    let identTerm ← liftTermElabM <| PrettyPrinter.delab (toExpr i)
    let key := nameOf i
    let src := Source.rootIdent (input ++ `global ++ key)
    let dst := Source.rootIdent (output ++ `global ++ key)
    let checked := mkIdent (`checked ++ key)
    match g with
    | .Gfun (.Internal _) =>
      elabCommand (← `(kernel_run $checked using
        AssignColors.sort_eq, Lib.Iteration.PrimIter.iterate_eq_iterateNative :
        linearizeGlobal $src = .OK $dst))
    | _ => elabCommand (← `(private theorem $checked : linearizeGlobal $src = .OK $dst := rfl))
    proof ← `(GlobalPass.cons $identTerm $checked $proof)
  let result := mkIdent `defs_eq
  let inputs := Source.rootIdent (input ++ `defs)
  let outputs := Source.rootIdent (output ++ `defs)
  elabCommand (← `(private theorem $result : GlobalPass.defs linearize $inputs = .OK $outputs := $proof))

end NautyVerified.Build.LinearizationProgram
