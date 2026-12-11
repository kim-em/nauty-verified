import NautyVerified.Build.ColorWorkQueues
import NautyVerified.Build.ColorWorkRun
import NautyVerified.Build.AllocationXTL
import NautyVerified.Build.LookupTable

namespace NautyVerified.Build.ColorWorkState
open CompCert4Lean Allocator ColorWorkVector ColorWorkSeed ColorWorkDegrees ColorWorkQueues

structure Layout where
  variables : Nat → Option Variable
  moveArray : Array (Nat × Nat)
  moveAt : Nat → Option (Nat × Nat)
  cacheSize : Nat

def Layout.Valid (e : Layout) (f : XFunction) :=
  (fun i => f.variables[i]?) = e.variables ∧ (fun i => e.moveArray[i]?) = e.moveAt

structure Graph where
  adj : Vec IndexSet
  pref : Vec IndexSet
  cost : Vec SpillCost
  present : IndexSet

def Graph.toGraph (g : Graph) : Interference := ⟨g.adj.array, g.pref.array, g.cost.array, g.present⟩

structure State where
  graph : Graph
  parents : Vec Nat
  active : IndexSet
  queues : Queues
  nodeMoves : Vec IndexSet
  workMoves : IndexSet
  activeMoves : IndexSet
  stack : List Nat
  coalesced : Nat
  degrees : Vec Nat

def State.toState (e : Layout) (s : State) : ColoringState :=
  ⟨s.graph.toGraph, s.parents.array, s.active, IndexSetCache.ofSet s.active e.cacheSize,
    s.queues.simplify, s.queues.freeze, s.queues.spill, e.moveArray, s.nodeMoves.array, s.workMoves,
    s.activeMoves, s.stack, s.coalesced, s.degrees.array⟩

def vars (e : Layout) (i : Nat) := (e.variables i).getD { type := .Tint }
def cls (e : Layout) (s : State) (i : Nat) := classOf (vars e i) ((s.graph.cost.read i).getD {})
def fixed (e : Layout) (i : Nat) := (vars e i).fixed.isSome
def neighbor (e : Layout) (s : State) (k i : Nat) :=
  let v := vars e i
  match v.fixed with
  | some (.R r) => machineClass r == k
  | some (.S ..) => false
  | none => s.active.contains i &&
      (if ((s.graph.cost.read i).getD {}).stackOnly then 2 else registerClass v.type) == k

def adj (e : Layout) (s : State) (i : Nat) : IndexSet :=
  ((s.graph.adj.read i).getD {}).foldl (fun a j => if neighbor e s (cls e s i) j then a.insert j else a) {}

def uncached (e : Layout) (s : State) (i : Nat) : Nat :=
  ((s.graph.adj.read i).getD {}).foldl (fun n j => if neighbor e s (cls e s i) j then n+1 else n) 0

def deg (e : Layout) (s : State) (i : Nat) : Nat :=
  match s.degrees.read i with | some n => n | none => uncached e s i

def pending (s : State) (i : Nat) : IndexSet :=
  ((s.nodeMoves.read i).getD {}).foldl (fun a m =>
    if s.workMoves.contains m || s.activeMoves.contains m then a.insert m else a) {}

def hasMoves (s : State) (i : Nat) : Bool :=
  ((s.nodeMoves.read i).getD {}).any fun m => s.workMoves.contains m || s.activeMoves.contains m

def root (s : State) := AllocationXTL.root s.parents.read s.parents.size

def classifyAt (e : Layout) (s : State) :=
  bucket s.active (deg e s) (fun i => capacity .empty (cls e s i)) (hasMoves s)

def refresh (e : Layout) (is : IndexSet) (s : State) :=
  { s with queues := run (classifyAt e s) is s.queues }

section
variable (e : Layout) (f : XFunction) (valid : e.Valid f)

include valid

theorem variable_eq : variableInfo f = vars e := by
  funext i
  simpa only [variableInfo, vars] using congrArg (fun get => ((get : Nat → Option Variable) i).getD { type := .Tint }) valid.1

variable (s : State)

theorem class_eq : nodeClass f (s.toState e).graph = cls e s := by
  funext i
  simp only [nodeClass, variable_eq e f valid, State.toState, Graph.toGraph, get_array, cls, classOf]
  cases (vars e i).fixed with
  | none => rfl
  | some l => cases l <;> rfl

theorem precolored_eq : precolored f = fixed e := by
  funext i
  simp only [precolored, variable_eq e f valid, fixed]

theorem cap_eq : nodeCapacity .empty f (s.toState e) = fun i => capacity .empty (cls e s i) := by
  funext i
  unfold nodeCapacity capacity
  rw [class_eq e f valid s]

theorem neighbor_eq : countsNeighbor f (s.toState e) = neighbor e s := by
  funext k i
  simp only [countsNeighbor, variable_eq e f valid, State.toState, IndexSetCache.contains_eq,
    Graph.toGraph, get_array, neighbor]
  cases (vars e i).fixed with
  | none => rfl
  | some l => cases l <;> rfl

theorem adjacent_eq : adjacent f (s.toState e) = adj e s := by
  funext i
  unfold adjacent adj
  rw [class_eq e f valid, neighbor_eq e f valid]
  simp only [State.toState, Graph.toGraph, get_array]

theorem uncached_eq : uncachedDegree f (s.toState e) = uncached e s := by
  funext i
  unfold uncachedDegree uncached
  rw [class_eq e f valid, neighbor_eq e f valid]
  simp only [State.toState, Graph.toGraph, get_array]

theorem degree_eq : degree f (s.toState e) = deg e s := by
  funext i
  unfold degree deg
  rw [ColorWorkState.uncached_eq e f valid]
  simp only [State.toState, get_array]
  cases s.degrees.read i <;> rfl

omit valid

theorem pending_eq : pendingMoves (s.toState e) = pending s := by
  funext i
  simp only [pendingMoves, State.toState, get_array, pending]
  rfl

theorem hasMoves_eq : hasPendingMoves (s.toState e) = hasMoves s := by
  funext i
  simp only [hasPendingMoves, State.toState, get_array, hasMoves]

theorem root_eq : rangeRoot (s.toState e).parents = root s :=
  AllocationXTL.root_eq _ _ _ (funext (get_array s.parents)) (size_array _)

include valid

theorem refresh_eq (is : IndexSet) :
    refreshNodes .empty f is (s.toState e) = (refresh e is s).toState e := by
  rw [ColorWorkQueues.refresh_eq]
  unfold atNode
  rw [degree_eq e f valid, cap_eq e f valid, hasMoves_eq]
  rfl
end

end NautyVerified.Build.ColorWorkState
