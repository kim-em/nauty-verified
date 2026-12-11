import NautyVerified.Build.ColorWorkState
import NautyVerified.Build.SparseColorInputs
import NautyVerified.Build.SparseColorInit

/-! Derive the initial coloring and its worklist representation from a function and graph. -/

namespace NautyVerified.Build.SparseColorStart

open Lean Elab Command CompCert4Lean Allocator ColorWorkMoves ColorWorkQueues ColorWorkState ColorWorkVector
open SparseAllocationCertificate (Output)

private def vector (n : Nat) (read : Nat → Option α) (fallback : α) : Vec α :=
  ⟨n, fun i => (read i).getD fallback, {}⟩

private theorem vector_array {α : Type} (a : Array α) (read : Nat → Option α) (fallback : α)
    (h : (fun i => a[i]?) = read) : (vector a.size read fallback).array = a := by
  subst read
  apply Array.ext
  · simp [vector]
  · intro i hi hj
    simp [vector, Vec.array, Vec.at]

private def graphOf (g : Interference) (adj pref : Nat → Option IndexSet) (cost : Nat → Option SpillCost) :
    Graph := ⟨vector g.adjacency.size adj {}, vector g.preferences.size pref {}, vector g.costs.size cost {}, g.present⟩

private theorem graph_eq (g : Interference) (adj pref : Nat → Option IndexSet) (cost : Nat → Option SpillCost)
    (ha : (fun i => g.adjacency[i]?) = adj) (hp : (fun i => g.preferences[i]?) = pref)
    (hc : (fun i => g.costs[i]?) = cost) : (graphOf g adj pref cost).toGraph = g := by
  simp only [Graph.toGraph, graphOf, vector_array _ _ _ ha, vector_array _ _ _ hp, vector_array _ _ _ hc]

private def parents (n : Nat) : Vec Nat := ⟨n, id, {}⟩
private theorem parent_array (n : Nat) : (parents n).array = (List.range n).toArray := by
  apply Array.ext <;> simp [parents, Vec.array, Vec.at]

private def start (n : Nat) (g : Graph) (a : IndexSet) (m : Moves) (qs : Queues) (degree : Nat → Option Nat) :
    ColorWorkState.State := {
  graph := g, parents := parents n, active := a, queues := qs, nodeMoves := m.nodeMoves,
  workMoves := m.work, activeMoves := {}, stack := [], coalesced := 0, degrees := vector n degree 0 }

private theorem toState_eq (n : Nat) (g : Interference) (fast : Graph) (a : IndexSet) (m : Moves)
    (ds : Array Nat) (qs : Queues) (read : Nat → Option Nat) (e : Layout)
    (hg : fast.toGraph = g) (hn : ds.size = n) (hr : (fun i => ds[i]?) = read)
    (hm : e.moveArray = m.moves) (hc : e.cacheSize = n) :
    install { materialize (ColorWorkSeed.seed n g a) m with degrees := ds } qs =
      (start n fast a m qs read).toState e := by
  subst n
  simp only [ColorWorkState.State.toState, start, hg, parent_array, vector_array _ _ _ hr, hc, hm]
  rfl

/-- Native replay inputs together with the namespace holding their checked Lean declarations. -/
structure CheckedStart where
  output : Output
  layout : Layout
  state : ColorWorkState.State

/-- Generate the lookup tables, initial queues, worklist layout and starting state.
The returned values drive native replay. The generated `valid` and `start_eq`
theorems justify those same inputs to the kernel. -/
def verify (o : Output) (f : XFunction) (g : Interference) (fn graph : Term) :
    CommandElabM CheckedStart := do
  let (m, counted) ← SparseColorInputs.verify o f g fn graph
  let qs ← SparseColorInit.verifyQueues o.path f counted fn graph (o.ref `moves)
    (o.ref `moves_eq) (o.ref `degrees_eq) (o.ref `input_eq) (o.ref `degree.correct) (o.ref `seed_active)
  let n := f.variables.size
  let len := quote n
  LookupTableCertificate.table (o.path ++ `moveTable) m.moves (← `(($(o.ref `moves)).moves))
  elabCommand (← `(def $(o.id `layout) : Layout :=
    ⟨$(o.ref `variables.read), ($(o.ref `moves)).moves, $(o.ref `moveTable.read), $len⟩))
  elabCommand (← `(theorem $(o.id `valid) : Layout.Valid $(o.ref `layout) $fn :=
    ⟨$(o.ref `variables.correct), $(o.ref `moveTable.correct)⟩))
  elabCommand (← `(def $(o.id `graph) :=
    graphOf $graph $(o.ref `adjacency.read) $(o.ref `preferences.read) $(o.ref `costs.read)))
  elabCommand (← `(def $(o.id `start) := start $len $(o.ref `graph) $(o.ref `active) $(o.ref `moves)
    $(o.ref `queues) $(o.ref `degree.read)))
  elabCommand (← `(theorem $(o.id `start_eq) :
    initialColoring .empty $fn $graph = ($(o.ref `start)).toState $(o.ref `layout) :=
    Eq.trans $(o.ref `correct) (toState_eq _ _ _ _ _ _ _ _ _ (graph_eq _ _ _ _
      $(o.ref `adjacency.correct) $(o.ref `preferences.correct) $(o.ref `costs.correct))
      rfl $(o.ref `degree.correct) rfl rfl)))
  let layout : Layout := ⟨fun i => f.variables[i]?, m.moves, fun i => m.moves[i]?, n⟩
  let fast := graphOf g (fun i => g.adjacency[i]?) (fun i => g.preferences[i]?) (fun i => g.costs[i]?)
  return ⟨o, layout, start n fast counted.active m qs (fun i => counted.degrees[i]?)⟩

/-- Build an independently importable coloring start from two named compiler values. -/
elab "certify_coloring_start " name:ident " for " fn:ident ", " graph:ident : command => do
  let f ← resolveGlobalConstNoOverload fn
  let g ← resolveGlobalConstNoOverload graph
  -- Measured: the default heartbeat budget suffices; recursion depth needs
  -- more than 10000 for both `refine_sg` rounds.
  elabCommand (← `(set_option maxRecDepth 20000 in
    run_cmd
      discard <| verify ⟨$(quote name.getId), ← getCurrNamespace⟩ $fn $graph
        (Source.rootIdent $(quote f)) (Source.rootIdent $(quote g))))

end NautyVerified.Build.SparseColorStart
