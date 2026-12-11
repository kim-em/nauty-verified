import NautyVerified.Build.KernelArrays
import NautyVerified.Build.LookupTable
import NautyVerified.Build.SparseAllocationInputs
import NautyVerified.Build.SpillWork

namespace NautyVerified.Build.SparseInsertionCertificate

open Lean Elab Command CompCert4Lean Allocator SpillWork SparseAllocationCertificate

deriving instance ToExpr for Equation
deriving instance ToExpr for SpillState
deriving instance ToExpr for SpillWork.Work

/-- Certify spill insertion in groups of 64 traversal steps, starting from the
original XTL and the cumulative requests for this production round. -/
def verify (o : Output) (f : XFunction) (requests : IndexSet) (round : Nat)
    (fn target : Ident) (requested : Term) : CommandElabM Unit := do
  let blocks := f.blocks
  let table := if h : 0 < blocks.size then RArray.ofArray blocks h else .leaf ⟨.xH, [], [], []⟩
  let value ← liftTermElabM <| table.toExpr (toTypeExpr XBlock) toExpr
  Source.addDef (o.root ++ o.path ++ `blocks) (mkApp (mkConst ``RArray [0]) (toTypeExpr XBlock)) value
  let tbl := o.ref `blocks
  let n := quote blocks.size
  let get := o.ref `blockAt
  elabCommand (← `(kernel_rfl $(o.id `blocks_eq) : ($fn).blocks.toList = LookupTable.values ($tbl).getImpl $n 0))
  elabCommand (← `(def $(o.id `blockAt) := LookupTable.read $n $tbl))
  elabCommand (← `(theorem $(o.id `lookup_eq) : (fun i => ($fn).blocks[i]?) = $get :=
    LookupTable.read_eq _ _ _ $(o.ref `blocks_eq)))
  let blockAt := LookupTable.read blocks.size table
  let mut w := start f blockAt
  let mut fuel := limit f w
  let budget := quote fuel
  o.save `initial w
  let first := o.ref `initial
  elabCommand (← `(def $(o.id `startPass) (f : XFunction) := start f $get))
  elabCommand (← `(kernel_run $(o.id `start_eq) : $(o.ref `startPass) $fn = $first))
  elabCommand (← `(def $(o.id `budget) := limit $fn))
  elabCommand (← `(kernel_run $(o.id `fuel_eq) using array_fold_eq : $(o.ref `budget) $first = $budget))
  let age := ageForRound round
  let ageTerm := quote age
  elabCommand (← `(def $(o.id `chunk) (p : Nat × SpillWork.Work) := steps (next $get $requested $ageTerm) p.1 p.2))
  let mut previous := first
  let mut segments : Array (Nat × Nat × Ident × Ident × Ident) := #[]
  while !w.pending.isEmpty do
    let mut count := 0
    while count < 64 && !w.pending.isEmpty do
      w ← checked "spill traversal" (next blockAt requests age w)
      count := count + 1
    unless count < fuel do throwError "{o.path}: spill insertion exhausted its fuel"
    fuel := fuel - count
    let k := Name.str `states s!"s{segments.size}"
    let th := Name.str `steps s!"s{segments.size}"
    liftCoreM <| addDecl <| .defnDecl {
      name := o.root ++ o.path ++ k, levelParams := [], type := toTypeExpr SpillWork.Work, value := toExpr w,
      hints := .abbrev, safety := .safe }
    let state := o.ref k
    elabCommand (← `(kernel_run $(o.id th) using array_for_eq, array_fold_eq, array_get_eq, array_set_eq :
      $(o.ref `chunk) ($(quote count), $previous) = .ok $state))
    segments := segments.push (fuel, count, previous, state, o.ref th)
    previous := state
  let reused := quote w.state.reloadsReused
  elabCommand (← `(kernel_rfl $(o.id `finished) :
    outcome $fn $requested $ageTerm $(quote fuel) $previous = .ok ($target, $reused)))
  let mut proof : Term := o.ref `finished
  for (remaining,count,before,after,segment) in segments.reverse do
    proof ← `(SpillWork.prepend $fn $get $(o.ref `lookup_eq) $requested $ageTerm $(quote remaining)
      $(quote count) (by decide) $before $after ($target,$reused) $segment $proof)
  elabCommand (← `(theorem $(mkIdent o.path) : insertSpills $fn $requested $(quote round) = .ok ($target,$reused) :=
    insert_of_run _ _ $(o.ref `lookup_eq) _ _ _ _ _ $(o.ref `start_eq) $(o.ref `fuel_eq) $proof))
  logInfo m!"{o.path} checked {segments.foldl (fun n p => n + p.2.1) 0} spill traversal steps"

end NautyVerified.Build.SparseInsertionCertificate
