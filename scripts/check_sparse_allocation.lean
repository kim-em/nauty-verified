import NautyVerified.Build.SparseRTL
import NautyVerified.Build.SparseAllocation
import NautyVerified.Build.SparseAllocationIndex

/-! Inventory the actual globals of the retained sparse RTL program. Run with
`lake env lean --run scripts/check_sparse_allocation.lean` after building the aggregate import. -/
namespace SparseAllocationInventory

open Lean Elab Command NautyVerified NautyVerified.Build CompCert4Lean Backend Common.AST

open SparseAllocationIndex

/-- Check that the registered equations actually discharge the program traversal for this global. -/
private def verifyGlobal (global cert : Name) : CommandElabM Unit := do
  let src := Source.rootIdent global
  let allocated ← liftCoreM <| member cert `allocated
  elabCommand (← `(example (i : ident) :
    transf_globdefs (fun _ => Allocation.transf_fundef config (Allocator.regalloc config .empty))
      (fun _ (v : Unit) => .OK v) [(i, $src)] = .OK [(i, .Gfun (.Internal $allocated))] := by
    simp only [sparse_allocation]))
  if (← get).messages.hasErrors then throwError "could not assemble the registered proof for {global}"

private structure Body where
  name : Name
  instructions : Nat
  rtl : Expr

run_cmd
  let saved ← liftCoreM certificates
  let mut bodies : Array Body := #[]
  let mut representatives : Std.HashMap Expr Name := {}
  for (i,d) in sparseRTL.live.prog_defs do
    let globdef.Gfun (fundef.Internal f) := (d : globdef RTL.fundef Unit) | continue
    let name := Source.nameLookup Source.sparse.names i
    let rtl := toExpr f
    bodies := bodies.push ⟨name, (Lib.Maps.PTree.elements f.fn_code).length, rtl⟩
    -- Prefer a body with an imported certificate as the representative of an equal pair.
    if !representatives.contains rtl || saved.contains (globalPrefix ++ name) then
      representatives := representatives.insert rtl name

  let mut proved := 0
  let mut openBodies : Std.HashSet Expr := {}
  let mut rows := #[]
  for body in bodies.toList.mergeSort (fun a b => a.instructions <= b.instructions) do
    let global := globalPrefix ++ body.name
    let rep := representatives[body.rtl]!
    let status ← if let some cert := saved.find? global then do
      verifyGlobal global cert
      proved := proved + 1
      pure "proved"
    else do
      unless saved.contains (globalPrefix ++ rep) do openBodies := openBodies.insert body.rtl
      pure "open"
    let sameAs ← if rep == body.name then pure "" else do
      let lhs := Source.rootIdent global
      let rhs := Source.rootIdent (globalPrefix ++ rep)
      let eqn ← Source.elabType (← `($lhs = $rhs))
      Source.addKernelRfl ((← getCurrNamespace) ++ `sameBody ++ body.name) eqn
      pure rep.toString
    rows := rows.push s!"{body.name}\t{body.instructions}\t{status}\t{sameAs}"
  let header := "function\trtl_instructions\tcertificate\tsame_rtl_as"
  let summary := s!"{proved}/{bodies.size} globals certified, {bodies.size - proved} open globals, " ++
    s!"{openBodies.size} distinct bodies still need allocation proofs"
  let report := (String.intercalate "\n" (header :: rows.toList), summary)
  Source.addDef ((← getCurrNamespace) ++ `report) (toTypeExpr (String × String)) (toExpr report)

end SparseAllocationInventory

def main : IO Unit := do
  IO.println SparseAllocationInventory.report.1
  IO.eprintln SparseAllocationInventory.report.2
