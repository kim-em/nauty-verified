import NautyVerified.Build.GlobalPass
import NautyVerified.Build.SparseAllocationIndex
import NautyVerified.Build.Compile
import CompCert4Lean.Backend.Allocation

namespace NautyVerified.Build.AllocationProgram

open Lean Elab Command CompCert4Lean Backend Common.AST

private abbrev allocate := Allocation.transf_fundef config (Allocator.regalloc config .empty)

private theorem internal {f out} (h : Allocation.transf_function config (Allocator.regalloc config .empty) f = .OK out) :
    GlobalPass.one (V := Unit) allocate (.Gfun (.Internal f)) = .OK (.Gfun (.Internal out)) := by
  simp [GlobalPass.one, allocate, Allocation.transf_fundef, transf_partial_fundef, h]

/-- Join per-function certificates along the actual list of retained globals. -/
def certifyDefs (rtl : RTL.program) (nameOf : ident → Name) (input output : Name)
    (certificateFor : Name → CoreM Name) : CommandElabM Unit := do
  let mut proof ← `((rfl : GlobalPass.defs (V := Unit) allocate [] = .OK []))
  for (i, d) in rtl.prog_defs.reverse do
    let identTerm ← liftTermElabM <| PrettyPrinter.delab (toExpr i)
    let key := nameOf i
    let src := Source.rootIdent (input ++ `global ++ key)
    let dst := Source.rootIdent (output ++ `global ++ key)
    let id := mkIdent (`checked ++ key)
    match d with
    | .Gfun (.Internal _) =>
      let cert ← liftCoreM <| certificateFor key
      let sourceEq ← liftCoreM <| SparseAllocationIndex.member cert `rtl_eq
      let passEq ← liftCoreM <| SparseAllocationIndex.member cert `transf_eq
      -- A certificate's input equation may be about its function's snapshot
      -- (`RTLSnapshot`); link the retained global to it by the kernel.
      let sourceName ← liftCoreM <| resolveGlobalConstNoOverloadCore (cert ++ `rtl_eq)
      let some (_, .const lhs _, _) := (← getConstInfo sourceName).type.eq?
        | throwError "unexpected input equation {sourceEq}"
      let srcName := input ++ `global ++ key
      if lhs != srcName then
        let env ← getEnv
        unless (env.find? srcName).bind (·.value?) == (env.find? lhs).bind (·.value?) do
          throwError "the RTL snapshot {lhs} differs from {srcName}; regenerate the snapshots with \
            `lake env lean scripts/snapshot_rtl.lean`"
        let link := (← getCurrNamespace) ++ `snapshot_eq ++ key
        Source.addKernelRfl link (← Source.elabType (← `($src = $(Source.rootIdent lhs))))
        elabCommand (← `(attribute [sparse_allocation] $(Source.rootIdent link)))
        elabCommand (← `(private theorem $id : GlobalPass.one allocate $src = .OK $dst := by
          rw [$(Source.rootIdent link):ident, ($sourceEq)]
          exact internal $passEq))
      else
        elabCommand (← `(private theorem $id : GlobalPass.one allocate $src = .OK $dst := by
          rw [($sourceEq)]
          exact internal $passEq))
    | _ => elabCommand (← `(private theorem $id : GlobalPass.one allocate $src = .OK $dst := rfl))
    proof ← `(GlobalPass.cons $identTerm $id $proof)
  let result := mkIdent `defs_eq
  let inputs := Source.rootIdent (input ++ `defs)
  let outputs := Source.rootIdent (output ++ `defs)
  elabCommand (← `(private theorem $result : GlobalPass.defs allocate $inputs = .OK $outputs := $proof))

end NautyVerified.Build.AllocationProgram
