import NautyVerified.Build.ColorWorkState

namespace NautyVerified.Build.ColorWorkState
open CompCert4Lean Allocator ColorWorkVector ColorWorkQueues
open CompilerOptimization.BoundedTreeCount

def briggsFast (e : Layout) (s : State) (l r : Nat) : Bool :=
  let k := capacity .empty (cls e s l)
  if k == 0 then false else
  let adjL := (s.graph.adj.read l).getD {}
  let adjR := (s.graph.adj.read r).getD {}
  let leftClass := cls e s l
  let rightClass := cls e s r
  let testL := fun i =>
    let d := deg e s i
    (d > k || fixed e i ||
      (d == k && !(adjR.contains i && neighbor e s rightClass i))) &&
      neighbor e s leftClass i
  let high := countSet testL k 0 adjL
  if high >= k then false else
  let testR := fun i =>
    (deg e s i >= k || fixed e i) && neighbor e s rightClass i &&
      !(adjL.contains i && neighbor e s leftClass i)
  countSet testR k high adjR < k

def georgeFast (e : Layout) (s : State) (l r : Nat) : Bool :=
  let rc := cls e s r
  let k := capacity .empty (cls e s l)
  let lf := fixed e l
  let adjL := (s.graph.adj.read l).getD {}
  ((s.graph.adj.read r).getD {}).all fun i =>
    !neighbor e s rc i || (if fixed e i then lf || adjL.contains i else deg e s i < k || adjL.contains i)

def can (e : Layout) (s : State) (l r : Nat) : Bool :=
  if fixed e l then georgeFast e s l r else
  let lc := (s.graph.cost.read l).getD {}
  let rc := (s.graph.cost.read r).getD {}
  briggsFast e s l r || (!lc.unspillable && !rc.unspillable &&
    ((rc.accesses <= 3 && georgeFast e s l r) || (lc.accesses <= 3 && georgeFast e s r l)))

theorem briggs_eq (e : Layout) (f : XFunction) (h : e.Valid f) (s : State) (l r : Nat) :
    briggs .empty f (s.toState e) l r = briggsFast e s l r := by
  rw [← briggsCount_eq]
  unfold briggsCount briggsFast
  simp only [cap_eq e f h, class_eq e f h, degree_eq e f h, precolored_eq e f h, neighbor_eq e f h]
  simp only [State.toState, Graph.toGraph, get_array]

theorem george_eq (e : Layout) (f : XFunction) (h : e.Valid f) (s : State) (l r : Nat) :
    george .empty f (s.toState e) l r = georgeFast e s l r := by
  unfold george georgeFast
  simp only [cap_eq e f h, class_eq e f h, degree_eq e f h, precolored_eq e f h, neighbor_eq e f h]
  simp only [State.toState, Graph.toGraph, get_array]

theorem can_eq (e : Layout) (f : XFunction) (h : e.Valid f) (s : State) (l r : Nat) :
    canCoalesce .empty f (s.toState e) l r = can e s l r := by
  unfold canCoalesce can
  simp only [precolored_eq e f h, george_eq e f h, briggs_eq e f h]
  simp only [State.toState, Graph.toGraph, get_array]

def cheaper (e : Layout) (s : State) (l r : Nat) : Bool :=
  let lc := (s.graph.cost.read l).getD {}
  let rc := (s.graph.cost.read r).getD {}
  if lc.unspillable != rc.unspillable then !lc.unspillable else
  let ld := max 1 (deg e s l)
  let rd := max 1 (deg e s r)
  lc.amount * rd * rd < rc.amount * ld * ld

theorem cheaper_eq (e : Layout) (f : XFunction) (h : e.Valid f) (s : State) :
    cheaperSpill f (s.toState e) = cheaper e s := by
  funext l r
  unfold cheaperSpill cheaper
  simp only [degree_eq e f h]
  simp only [State.toState, Graph.toGraph, get_array]

end NautyVerified.Build.ColorWorkState
