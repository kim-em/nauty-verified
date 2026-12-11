import NautyVerified.Build.ColorWorkQueues

namespace NautyVerified.Build.SparseColorInit

open Lean Elab Command CompCert4Lean Allocator ColorWorkQueues ColorWorkInit ColorWorkMoves

private theorem of_checkpoints {c : AllocationContext} {f : XFunction} {g : Interference}
    {moved counted : ColoringState} {active : IndexSet} {classify : Nat → Bucket} {qs : Queues}
    (hm : moves c f g (start f g) = moved) (hd : degrees f moved = counted)
    (ha : (start f g).active = active) (hb : atNode c f counted = classify)
    (hq : run classify active (current counted) = qs) :
    initialColoring c f g = install counted qs := by
  grind only [= initial_eq, = refresh_eq, classifyNodes]

-- Read the witness from its checked equation without unfolding either side.
private abbrev checkpointValue {α : Type} {x y : α} (_ : x = y) := y

/-- Build and check the initial simplify, freeze, and spill queues from a round’s
checked move, degree, and lookup tables, then recover the production initial state. -/
def verifyQueues (name : Name) (f : XFunction) (withDegrees : ColoringState)
    (fn graph moves movesEq degreesEq inputEq degreeReadEq activeEq : Term) : CommandElabM Queues := do
  let initial ← `(checkpointValue $degreesEq)
  let input ← `(checkpointValue $inputEq)
  let degree ← `(checkpointValue $degreeReadEq)
  let active ← `(checkpointValue $activeEq)
  let ns ← getCurrNamespace
  let id := fun k => mkIdent (name ++ k)
  let ref := fun k => Source.rootIdent (ns ++ name ++ k)
  let qs := run (atNode .empty f withDegrees) withDegrees.active (current withDegrees)
  Source.addDef (ns ++ name ++ `queues) (toTypeExpr Queues) (toExpr qs)
  elabCommand (← `(def $(id `readMoves) := ($moves).nodeMoves.read))
  elabCommand (← `(theorem $(id `movesRead) : (fun i : Nat => ($initial).nodeMoves[i]?) = $(ref `readMoves) := by
    funext i
    exact ColorWorkVector.get_array _ i))
  elabCommand (← `(def $(id `bucket) := lookupNode .empty $fn $initial $input $degree $(ref `readMoves)))
  elabCommand (← `(theorem $(id `bucketEq) : atNode .empty $fn $initial = $(ref `bucket) :=
    atNode_eq _ _ _ _ $inputEq _ $degreeReadEq _ $(ref `movesRead)))
  elabCommand (← `(kernel_rfl $(id `checked) : run $(ref `bucket) $active (current $initial) = $(ref `queues)))
  elabCommand (← `(def $(id `state) := install $initial $(ref `queues)))
  elabCommand (← `(theorem $(id `correct) : initialColoring .empty $fn $graph = $(ref `state) :=
    of_checkpoints ($movesEq) ($degreesEq) ($activeEq) $(ref `bucketEq) $(ref `checked)))

  return qs

end NautyVerified.Build.SparseColorInit
