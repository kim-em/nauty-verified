import NautyVerified.Build.ColorWorkDegrees
import NautyVerified.Build.ColorWorkMemo
import NautyVerified.Build.SparseAllocationInputs

/-! Checked inputs to coloring initialization for one concrete allocation round. -/

namespace NautyVerified.Build.SparseColorInputs

open Lean Elab Command CompCert4Lean Allocator ColorWorkSeed ColorWorkMoves ColorWorkDegrees
open ColorWorkVector
open SparseAllocationCertificate (Output)

private def collectMoves (p : Nat × List (Nat × Nat)) := p.2.foldl add (empty p.1)

private def emptyNodeMoves (_ : Nat) : IndexSet := {}

/-- Preserve the shape of the node-to-move map so the worklist can replay sparse writes. -/
private def saveMoves (o : Output) (n : Nat) (m : Moves) : CommandElabM Unit := do
  let tree := AllocationIndex.pack m.nodeMoves.updates.inner.inner
  let ty := toTypeExpr IndexSet
  let checked := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let store := mkApp3 (mkConst ``AllocationIndex.asMap) ty (toExpr tree) checked
  let nodes := mkApp4 (mkConst ``Vec.mk) ty (toExpr n) (mkConst ``emptyNodeMoves) store
  Source.addDef (o.root ++ o.path ++ `moves) (mkConst ``Moves)
    (mkApp3 (mkConst ``Moves.mk) (toExpr m.moves) nodes (toExpr m.work))

/-- Tabulate the variable and graph projections and check the initial active set and move pairs. -/
private def verifySeed (o : Output) (f : XFunction) (g : Interference) (fn graph : Term) :
    CommandElabM (IndexSet × List (Nat × Nat)) := do
  LookupTableCertificate.table (o.path ++ `variables) f.variables (← `(($fn).variables))
  LookupTableCertificate.table (o.path ++ `adjacency) g.adjacency (← `(($graph).adjacency))
  LookupTableCertificate.table (o.path ++ `preferences) g.preferences (← `(($graph).preferences))
  LookupTableCertificate.table (o.path ++ `costs) g.costs (← `(($graph).costs))
  let q := input f g
  let a := active q.vars g.present
  let ps := pairs .empty q g
  o.save `active a
  o.save `pairs ps
  elabCommand (← `(def $(o.id `input) : Input :=
    ⟨$(o.ref `variables.read), $(o.ref `costs.read), $(o.ref `preferences.read)⟩))
  elabCommand (← `(theorem $(o.id `input_eq) : input $fn $graph = $(o.ref `input) := by
    unfold input $(o.ref `input)
    rw [($(o.ref `variables.correct)), ($(o.ref `costs.correct)), ($(o.ref `preferences.correct))]))
  elabCommand (← `(kernel_rfl $(o.id `active_eq) : active $(o.ref `variables.read) ($graph).present = $(o.ref `active)))
  elabCommand (← `(kernel_rfl $(o.id `pairs_eq) : pairs .empty $(o.ref `input) $graph = $(o.ref `pairs)))
  elabCommand (← `(theorem $(o.id `seed_active) : (ColorWorkInit.start $fn $graph).active = $(o.ref `active) := by
    rw [start_eq $fn $graph _ $(o.ref `variables.correct), ($(o.ref `active_eq))]
    rfl))
  return (a, ps)

/-- Generate the active set, move state, counted neighbors, and degree table. Each
saved value has an equation connecting it to the production coloring initialization. -/
def verify (o : Output) (f : XFunction) (g : Interference) (fn graph : Term) :
    CommandElabM (Moves × ColoringState) := do
  let (a, ps) ← verifySeed o f g fn graph
  let n := f.variables.size
  let len := quote n
  let m := collectMoves (n, ps)
  saveMoves o n m
  let moved := materialize (seed n g a) m
  let before := o.ref `beforeDegrees
  elabCommand (← `(kernel_run $(o.id `moves_fold) : collectMoves ($len, $(o.ref `pairs)) = $(o.ref `moves)))
  elabCommand (← `(def $(o.id `beforeDegrees) := materialize (seed $len $graph $(o.ref `active)) $(o.ref `moves)))
  elabCommand (← `(theorem $(o.id `moves_eq) :
    ColorWorkInit.moves .empty $fn $graph (ColorWorkInit.start $fn $graph) = $before :=
    of_pairs _ _ _ rfl _ $(o.ref `input_eq) _ $(o.ref `active_eq) _ $(o.ref `pairs_eq) _ $(o.ref `moves_fold)))

  let q := input f g
  let neighbor := counted q a
  ColorWorkMemo.save (o.path ++ `neighbors) neighbor n (← `(counted $(o.ref `input) $(o.ref `active)))
  let degrees := (List.range n).toArray.map (count (classAt q) neighbor (fun i => g.adjacency[i]?))
  o.save `degrees degrees
  elabCommand (← `(kernel_rfl $(o.id `degree_list) :
    ((List.range $len).map (count (classAt $(o.ref `input)) $(o.ref `neighbors.read) $(o.ref `adjacency.read))).toArray =
      $(o.ref `degrees)))
  LookupTableCertificate.table (o.path ++ `degree) degrees (o.ref `degrees)
  elabCommand (← `(def $(o.id `countedState) := { $before with degrees := $(o.ref `degrees) : ColoringState }))
  elabCommand (← `(theorem $(o.id `degrees_eq) : ColorWorkInit.degrees $fn $before = $(o.ref `countedState) :=
    with_degrees _ _ $len rfl _ $(o.ref `input_eq) _ $(o.ref `adjacency.correct) _
      $(o.ref `neighbors.correct) _ $(o.ref `degree_list)))
  return (m, { moved with degrees })

end NautyVerified.Build.SparseColorInputs
