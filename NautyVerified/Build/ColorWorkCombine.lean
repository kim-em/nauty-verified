import NautyVerified.Build.ColorWorkMergeGraph

namespace NautyVerified.Build.ColorWorkState
open CompCert4Lean Allocator ColorWorkVector

private def oldDegree (f : XFunction) (s : ColoringState) (l r i : Nat) :=
  let c := nodeClass f s.graph i
  let right := if countsNeighbor f s c r then 1 else 0
  let left := if (s.graph.adjacency[i]?.getD {}).contains l && countsNeighbor f s c l then 1 else 0
  degree f s i - right - left

private def previous (e : Layout) (s : State) (l r : Nat) (ns : IndexSet) :=
  ns.toList.filterMap fun i =>
    if i == l || i == r then none else
      let c := cls e s i
      let right := if neighbor e s c r then 1 else 0
      let left := if ((s.graph.adj.read i).getD {}).contains l && neighbor e s c l then 1 else 0
      some (i, deg e s i - right - left)

private def counts (f : XFunction) (s : ColoringState) (l r : Nat) (ns : IndexSet) : Array (Nat × Nat) :=
  ns.foldl (fun a i => if i == l || i == r then a else a.push (i, oldDegree f s l r i)) #[]

private theorem collect (xs : List Nat) (skip : Nat → Bool) (fn : Nat → α) (init : Array α) :
    (xs.foldl (fun a i => if skip i then a else a.push (fn i)) init).toList =
      init.toList ++ xs.filterMap fun i => if skip i then none else some (fn i) := by
  induction xs generalizing init with
  | nil => simp
  | cons i xs ih => cases h : skip i <;> simp [h, ih, List.append_assoc]

private theorem counts_eq (e : Layout) (f : XFunction) (v : e.Valid f) (s : State) (l r : Nat) (ns : IndexSet) :
    (counts f (s.toState e) l r ns).toList = previous e s l r ns := by
  simp only [counts, Std.TreeSet.foldl_eq_foldl_toList, collect, List.nil_append,
    oldDegree, class_eq e f v, degree_eq e f v, neighbor_eq e f v, previous]
  simp only [State.toState, Graph.toGraph, get_array]

private def mergedCost (l r : SpillCost) : SpillCost :=
  ⟨l.amount + r.amount, l.accesses + r.accesses, l.unspillable || r.unspillable, l.stackOnly || r.stackOnly⟩

private def mergedRaw (l r : Nat) (ns : IndexSet) (g : Interference) : Interference :=
  let g := forIn (m := Id) ns.toList g (redirectRaw l r)
  let g := forIn (m := Id) (g.preferences[r]?.getD {}).toList g (redirectPrefRaw l r)
  { g with costs := g.costs.set! l (mergedCost (g.costs[l]?.getD {}) (g.costs[r]?.getD {})) }

private def merged (l r : Nat) (ns : IndexSet) (g : Graph) :=
  let g := ns.toList.foldl (redirect l r) g
  let g := ((g.pref.read r).getD {}).toList.foldl (redirectPref l r) g
  { g with cost := g.cost.write l (mergedCost ((g.cost.read l).getD {}) ((g.cost.read r).getD {})) }

private theorem merged_eq (l r : Nat) (ns : IndexSet) (g : Graph) :
    mergedRaw l r ns g.toGraph = (merged l r ns g).toGraph := by
  unfold mergedRaw merged
  rw [redirect_loop]
  dsimp only [pure]
  rw [redirect_pref_loop]
  simp only [pure, Graph.toGraph, get_array, set_array]

private def joined (l r : Nat) (g : Graph) (s : State) :=
  { s with graph := g, parents := s.parents.write r l, active := s.active.erase r
           nodeMoves := s.nodeMoves.write l (setUnion ((s.nodeMoves.read l).getD {}) ((s.nodeMoves.read r).getD {}))
           coalesced := s.coalesced + 1 }

private def joinedRaw (l r : Nat) (g : Interference) (s : ColoringState) :=
  { s with graph := g, parents := s.parents.set! r l, active := s.active.erase r
           activeCache := IndexSetCache.erase s.active s.activeCache r
           nodeMoves := s.nodeMoves.set! l (setUnion (s.nodeMoves[l]?.getD {}) (s.nodeMoves[r]?.getD {}))
           coalesced := s.coalesced + 1 }

private theorem joined_eq (e : Layout) (l r : Nat) (g : Graph) (s : State) :
    joinedRaw l r g.toGraph (s.toState e) = (joined l r g s).toState e := by
  simp only [joinedRaw, joined, State.toState, set_array, get_array, erase_cache]

private def installDegrees (s : State) (xs : List (Nat × Nat)) : State :=
  {s with degrees := xs.foldl (fun a (i, n) => a.write i n) s.degrees}

private theorem install_eq (e : Layout) (s : State) (xs : List (Nat × Nat)) :
    {s.toState e with degrees := xs.foldl (fun (a : Array Nat) (i,n) => a.set! i n) s.degrees.array } =
      (installDegrees s xs).toState e := by
  have loop := List.foldl_hom Vec.array (l := xs) (init := s.degrees)
    (g₂ := fun (a : Array Nat) (p : Nat × Nat) => a.set! p.1 p.2)
    (g₁ := fun a (p : Nat × Nat) => a.write p.1 p.2) (fun _ p => set_array _ p.1 p.2)
  simp only [installDegrees, State.toState, loop]

private def adjust (e : Layout) (s : State) (l : Nat) (xs : List (Nat × Nat)) :=
  installDegrees s (xs.map fun (i, n) => (i, n + (if neighbor e s (cls e s i) l then 1 else 0)))

private def adjustRaw (f : XFunction) (s : ColoringState) (l : Nat) (xs : Array (Nat × Nat)) :=
  let ps := xs.map fun (i, n) => (i, n + (if countsNeighbor f s (nodeClass f s.graph i) l then 1 else 0))
  {s with degrees := ps.foldl (fun a (i, n) => a.set! i n) s.degrees}

private theorem adjust_eq (e : Layout) (f : XFunction) (v : e.Valid f) (s : State) (l : Nat) (xs : Array (Nat × Nat)) :
    adjustRaw f (s.toState e) l xs = (adjust e s l xs.toList).toState e := by
  unfold adjustRaw adjust
  dsimp only
  rw [← Array.foldl_toList, Array.toList_map, class_eq e f v, neighbor_eq e f v]
  exact install_eq e s _

private def recompute (e : Layout) (s : State) (ns : IndexSet) :=
  installDegrees s (ns.toList.map fun i => (i, uncached e s i))

private theorem recompute_eq (e : Layout) (f : XFunction) (v : e.Valid f) (s : State) (ns : IndexSet) :
    refreshDegrees f ns (s.toState e) = (recompute e s ns).toState e := by
  unfold refreshDegrees recompute
  rw [uncached_eq e f v]
  exact install_eq e s _

def combine (e : Layout) (l r : Nat) (s : State) : State :=
  let ns := (s.graph.adj.read r).getD {}
  let old := previous e s l r ns
  let t := joined l r (merged l r ns s.graph) s
  let t := enable (ns.insert l) t
  let t := adjust e t l old
  refresh e ((ns.insert l).insert r) (recompute e t (setOfList [l, r]))

private theorem splitCombine (f : XFunction) (l r : Nat) (s : ColoringState) :
    combineNodes .empty f l r s =
      (let ns := s.graph.adjacency[r]?.getD {}
       let old := counts f s l r ns
       let t := joinedRaw l r (mergedRaw l r ns s.graph) s
       let t := enableMoves (ns.insert l) t
       let t := adjustRaw f t l old
       refreshNodes .empty f ((ns.insert l).insert r) (refreshDegrees f (setOfList [l,r]) t)) := by
  rfl

theorem combine_eq (e : Layout) (f : XFunction) (v : e.Valid f) (l r : Nat) (s : State) :
    combineNodes .empty f l r (s.toState e) = (combine e l r s).toState e := by
  rw [splitCombine]
  dsimp only
  have rows : (s.toState e).graph.adjacency[r]? = s.graph.adj.read r := get_array _ _
  rw [rows, show (s.toState e).graph = s.graph.toGraph from rfl, merged_eq, joined_eq, enable_eq, adjust_eq e f v, counts_eq e f v, recompute_eq e f v, refresh_eq e f v]
  rfl

end NautyVerified.Build.ColorWorkState
