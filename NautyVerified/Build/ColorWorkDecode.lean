import NautyVerified.Build.ColorWorkState
import NautyVerified.Source.Unit

namespace NautyVerified.Build.ColorWorkDecode
open Lean Elab Command CompCert4Lean Allocator ColorWorkVector ColorWorkState

/-- Reconstruct a vector in index order so the kernel can compare it with an array literal. -/
def values (v : Vec α) := LookupTable.values v.at v.size 0

theorem array_eq (v : Vec α) (a : Array α) (h : values v = a.toList) : v.array = a := by
  apply Array.ext_getElem?
  intro i
  rw [get_array, ← Array.getElem?_toList, ← h]
  by_cases hi : i < v.size <;> simp [values, LookupTable.values_get, Vec.read, hi]

/-- Insert the six verified arrays while preserving the other fields of the fast state. -/
def fields (e : Layout) (s : ColorWorkState.State) (a : ColoringState) : ColoringState :=
  ⟨⟨a.graph.adjacency, a.graph.preferences, a.graph.costs, s.graph.present⟩,
    a.parents, s.active, IndexSetCache.ofSet s.active e.cacheSize,
    s.queues.simplify, s.queues.freeze, s.queues.spill, e.moveArray, a.nodeMoves,
    s.workMoves, s.activeMoves, s.stack, s.coalesced, a.degrees⟩

theorem decoded (e : Layout) (s : ColorWorkState.State) (a : ColoringState)
    (adj : values s.graph.adj = a.graph.adjacency.toList)
    (pref : values s.graph.pref = a.graph.preferences.toList)
    (cost : values s.graph.cost = a.graph.costs.toList)
    (parents : values s.parents = a.parents.toList)
    (moves : values s.nodeMoves = a.nodeMoves.toList)
    (degrees : values s.degrees = a.degrees.toList)
    (rest : fields e s a = a) : s.toState e = a := by
  calc
    s.toState e = fields e s a := by
      simp only [ColorWorkState.State.toState, Graph.toGraph, fields, array_eq _ _ adj,
        array_eq _ _ pref, array_eq _ _ cost, array_eq _ _ parents, array_eq _ _ moves,
        array_eq _ _ degrees]
    _ = a := rest

/-- Check the terminal fast state's arrays and remaining fields against a concrete coloring state. -/
def verify (name : Name) (fast layout expected : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun k => mkIdent (name ++ k)
  let ref := fun k => Source.rootIdent (ns ++ name ++ k)
  let check := fun (k : Name) (v a : Term) => do
    elabCommand (← `(kernel_rfl $(id k) : values $v = ($a).toList))
  check `adj (← `(($fast).graph.adj)) (← `(($expected).graph.adjacency))
  check `pref (← `(($fast).graph.pref)) (← `(($expected).graph.preferences))
  check `cost (← `(($fast).graph.cost)) (← `(($expected).graph.costs))
  check `parents (← `(($fast).parents)) (← `(($expected).parents))
  check `moves (← `(($fast).nodeMoves)) (← `(($expected).nodeMoves))
  check `degrees (← `(($fast).degrees)) (← `(($expected).degrees))
  elabCommand (← `(kernel_rfl $(id `rest) : fields $layout $fast $expected = $expected))
  elabCommand (← `(theorem $(mkIdent name) : ColorWorkState.State.toState $layout $fast = $expected :=
    decoded $layout $fast $expected $(ref `adj) $(ref `pref) $(ref `cost) $(ref `parents)
      $(ref `moves) $(ref `degrees) $(ref `rest)))

end NautyVerified.Build.ColorWorkDecode
