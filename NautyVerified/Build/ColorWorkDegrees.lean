import NautyVerified.Build.ColorWorkMoves

namespace NautyVerified.Build.ColorWorkDegrees
open CompCert4Lean Allocator ColorWorkSeed

def classAt (q : Input) (i : Nat) := classOf ((q.vars i).getD { type := .Tint }) ((q.costs i).getD {})

def counted (q : Input) (a : IndexSet) (i : Nat) : Option Nat :=
  let v := (q.vars i).getD { type := .Tint }
  match v.fixed with
  | some (.R r) => some (machineClass r)
  | some (.S ..) => none
  | none => if a.contains i then
      some (if ((q.costs i).getD {}).stackOnly then 2 else registerClass v.type) else none

theorem counts_eq (f : XFunction) (s : ColoringState) (k i : Nat) :
    countsNeighbor f s k i = (counted (input f s.graph) s.active i == some k) := by
  unfold countsNeighbor counted input variableInfo
  simp only [IndexSetCache.contains_eq]
  cases h : (f.variables[i]?.getD { type := .Tint }).fixed with
  | none => cases s.active.contains i <;> rfl
  | some l => cases l <;> rfl

def count (cls : Nat → Nat) (neighbor : Nat → Option Nat) (edges : Nat → Option IndexSet) (i : Nat) :=
  let k := cls i
  ((edges i).getD {}).foldl (fun d j => if neighbor j == some k then d+1 else d) 0

theorem uncached_eq (f : XFunction) (s : ColoringState) :
    uncachedDegree f s = count (classAt (input f s.graph)) (counted (input f s.graph) s.active)
      (fun i => s.graph.adjacency[i]?) := by
  funext i
  simp only [uncachedDegree, count, counts_eq]
  rfl

theorem with_degrees (f : XFunction) (s : ColoringState) (n : Nat) (hn : f.variables.size = n)
    (q : Input) (hq : input f s.graph = q) (adj : Nat → Option IndexSet)
    (hj : (fun i => s.graph.adjacency[i]?) = adj) (neighbor : Nat → Option Nat)
    (hc : counted q s.active = neighbor) (d : Array Nat)
    (hd : ((List.range n).map (count (classAt q) neighbor adj)).toArray = d) :
    ColorWorkInit.degrees f s = { s with degrees := d } := by
  unfold ColorWorkInit.degrees
  rw [hn, uncached_eq, hq, hj, hc, List.map_toArray, hd]

end NautyVerified.Build.ColorWorkDegrees
