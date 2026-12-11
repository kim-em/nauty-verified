import NautyVerified.Build.ColorWorkCoalesce
import NautyVerified.Build.ColorWorkCombine

namespace NautyVerified.Build.ColorWorkState
open CompCert4Lean Allocator ColorWorkVector ColorWorkRun

def endpoints (e : Layout) (s : State) (m : Nat) : Nat × Nat :=
  let (x,y) := (e.moveAt m).getD (0,0)
  let x := root s x
  let y := root s y
  if fixed e y then (y,x) else (x,y)

def coalesceWith (merge : Nat → Nat → State → State) (e : Layout) (m : Nat) (s : State) : State :=
  let t := {s with workMoves := s.workMoves.erase m}
  let (l,r) := endpoints e t m
  if l == r || fixed e r || ((t.graph.adj.read l).getD {}).contains r then
    refresh e (setOfList [l,r]) t
  else if can e t l r then merge l r t else {t with activeMoves := t.activeMoves.insert m}

theorem coalesce_eq (e : Layout) (f : XFunction) (v : e.Valid f)
    (merge : Nat → Nat → State → State)
    (ok : ∀ l r s, combineNodes .empty f l r (s.toState e) = (merge l r s).toState e)
    (m : Nat) (s : State) :
    coalesceMove .empty f m (s.toState e) = (coalesceWith merge e m s).toState e := by
  let t := {s with workMoves := s.workMoves.erase m}
  have update : {s.toState e with workMoves := (s.toState e).workMoves.erase m} = t.toState e := rfl
  unfold coalesceMove
  rw [update]
  have get : (t.toState e).moves[m]? = e.moveAt m := congrFun v.2 m
  simp only [get, root_eq, precolored_eq e f v]
  let a := (e.moveAt m).getD (0,0)
  have hh (l : Nat) : (t.toState e).graph.adjacency[l]? = t.graph.adj.read l := get_array _ _
  simp only [hh, can_eq e f v, ok, refresh_eq e f v]
  unfold coalesceWith endpoints
  change _ = (let (l,r) := (let (x,y) := a; if fixed e (root t y) then (root t y, root t x)
          else (root t x, root t y))
        if l == r || fixed e r || ((t.graph.adj.read l).getD {}).contains r then
          refresh e (setOfList [l,r]) t
        else if can e t l r then merge l r t else {t with activeMoves := t.activeMoves.insert m}).toState e
  generalize hxy : (e.moveAt m).getD (0,0) = a' at *
  dsimp only [a]
  rw [hxy]
  obtain ⟨x,y⟩ := a'
  cases fixed e (root t y) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals split <;> first | rfl | split <;> rfl

def chooseFast (e : Layout) (s : State) : Choice :=
  if let some i := s.queues.simplify.min? then .remove i
  else if let some m := s.workMoves.min? then .coalesce m
  else if let some i := s.queues.freeze.min? then .freeze i
  else if let some first := s.queues.spill.min? then
    .spill (s.queues.spill.foldl (fun best i => if cheaper e s i best then i else best) first)
  else .done

theorem choose_eq (e : Layout) (f : XFunction) (v : e.Valid f) (s : State) :
    choose f (s.toState e) = chooseFast e s := by
  unfold choose chooseFast
  rw [cheaper_eq e f v]
  rfl

def nextWith (merge : Nat → Nat → State → State) (e : Layout) (s : State) : Option State :=
  match chooseFast e s with
  | .remove i => some (remove e i s)
  | .coalesce m => some (coalesceWith merge e m s)
  | .freeze i => some (freeze e i s)
  | .spill i => some (remove e i (freeze e i s))
  | .done => none

theorem next_sound (e : Layout) (f : XFunction) (v : e.Valid f)
    (merge : Nat → Nat → State → State)
    (ok : ∀ l r s, combineNodes .empty f l r (s.toState e) = (merge l r s).toState e)
    (n : Nat) (s : State) :
    colorWorklists .empty f (n+1) (s.toState e) = match nextWith merge e s with
      | none => .ok (s.toState e)
      | some t => colorWorklists .empty f n (t.toState e) := by
  rw [unfold_run, choose_eq e f v]
  unfold nextWith
  cases chooseFast e s <;> simp only [advance, remove_eq e f v, coalesce_eq e f v merge ok, freeze_eq e f v]


def fastStep (e : Layout) : State → Option State := nextWith (combine e) e

theorem fastStep_sound (e : Layout) (f : XFunction) (valid : e.Valid f) (n : Nat) (s : State) :
    colorWorklists .empty f (n+1) (s.toState e) = match fastStep e s with
      | none => .ok (s.toState e)
      | some t => colorWorklists .empty f n (t.toState e) :=
  next_sound e f valid (combine e) (combine_eq e f valid) n s

end NautyVerified.Build.ColorWorkState
