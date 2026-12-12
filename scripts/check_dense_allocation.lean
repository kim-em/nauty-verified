import NautyVerified.Build.DenseAllocationProgram

/-! Report a certificate for every internal function in the retained dense RTL.
Run `lake env lean --run scripts/check_dense_allocation.lean` after building DenseAllocation. -/
namespace DenseAllocationInventory

open Lean Elab Command NautyVerified NautyVerified.Build CompCert4Lean Backend Common.AST

run_cmd
  let mut rows := #[]
  let mut reused : Nat := 0
  for (i, d) in denseRTL.live.prog_defs do
    let .Gfun (.Internal f) := d | continue
    let key := Source.nameLookup Source.dense.names i
    let cert := DenseAllocations.certificateName key
    let src := Source.rootIdent (`NautyVerified.Build.denseRTL.live.global ++ key)
    let member := fun field => liftCoreM (SparseAllocationIndex.member cert field)
    let rtl ← member `rtl
    let types ← member `types
    let out ← member `allocated
    let sourceEq ← member `rtl_eq
    let allocEq ← member `regalloc_eq
    let valid ← member `validator_accepts
    let passEq ← member `transf_eq
    -- Certificates read their function's snapshot; `allocation_eq` links it to the global.
    let link := Source.rootIdent (`NautyVerified.Build.denseLTL.snapshot_eq ++ key)
    elabCommand (← `(example : $src = .Gfun (.Internal $rtl) := by
      first | exact $sourceEq | exact Eq.trans $link $sourceEq))
    elabCommand (← `(example : Allocator.regalloc config .empty $rtl = .OK $out := $allocEq))
    elabCommand (← `(example : Allocation.check_function config $rtl $out $types = .OK () := $valid))
    elabCommand (← `(example :
      Allocation.transf_function config (Allocator.regalloc config .empty) $rtl = .OK $out := $passEq))
    let origin ← resolveGlobalConstNoOverloadCore (cert ++ `transf_eq)
    if !(`NautyVerified.Build.DenseAllocations).isPrefixOf origin then reused := reused + 1
    rows := rows.push s!"{key}\t{(Lib.Maps.PTree.elements f.fn_code).length}\t{origin}"
  Source.addDef ((← getCurrNamespace) ++ `report) (toTypeExpr (List String × Nat)) (toExpr (rows.toList, reused))

end DenseAllocationInventory

def main : IO Unit := do
  let (rows, reused) := DenseAllocationInventory.report
  IO.println "function\trtl_instructions\tpass_theorem"
  for row in rows do IO.println row
  IO.eprintln s!"{rows.length} dense functions certified, {reused} allocations reused, {rows.length - reused} new"
