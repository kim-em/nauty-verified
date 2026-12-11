import NautyVerified.Build.ColorWorkInit

namespace NautyVerified.Build.ColorWorkSeed

open CompCert4Lean Allocator

def active (vars : Nat → Option Variable) (present : IndexSet) : IndexSet :=
  present.foldl (fun result i => if ((vars i).getD {type := .Tint}).fixed.isSome
    then result else result.insert i) {}

def seed (n : Nat) (g : Interference) (a : IndexSet) : ColoringState :=
  { graph := g, active := a, activeCache := IndexSetCache.ofSet a n
    parents := (List.range n).toArray, nodeMoves := Array.replicate n {} }

theorem start_eq (f : XFunction) (g : Interference) (vars : Nat → Option Variable)
    (hv : (fun i => f.variables[i]?) = vars) :
    ColorWorkInit.start f g = seed f.variables.size g (active vars g.present) := by
  subst vars
  rfl

-- The same move numbering is used in both node lists and the global queue.
structure MoveState where
  moves : Array (Nat × Nat) := #[]
  nodeMoves : Array IndexSet
  workMoves : IndexSet := {}

def record (p : Nat × Nat) (s : MoveState) : MoveState :=
  let (l,r) := p
  let n := s.moves.size
  let a := (s.nodeMoves[l]?.getD {}).insert n
  let b := (s.nodeMoves[r]?.getD {}).insert n
  ⟨s.moves.push p, (s.nodeMoves.set! l a).set! r b, s.workMoves.insert n⟩

def recordIn (s : ColoringState) (m : MoveState) : ColoringState :=
  { s with moves := m.moves, nodeMoves := m.nodeMoves, workMoves := m.workMoves }

def classOf (v : Variable) (c : SpillCost) : Nat :=
  match v.fixed with
  | some (.R r) => machineClass r
  | _ => if c.stackOnly then 2 else registerClass v.type

def register (v : Variable) : Bool :=
  match v.fixed with
  | some (.S ..) => false
  | _ => true

def allowed (c : AllocationContext) (v : Variable) : Bool :=
  match v.fixed with
  | some (.R r) => (registerPool c (machineClass r)).any (regEqual r)
  | _ => true

structure Input where
  vars : Nat → Option Variable
  costs : Nat → Option SpillCost
  preferences : Nat → Option IndexSet

def input (f : XFunction) (g : Interference) : Input :=
  ⟨fun i => f.variables[i]?, fun i => g.costs[i]?, fun i => g.preferences[i]?⟩

def accept (c : AllocationContext) (q : Input) (l r : Nat) : Bool :=
  let var := fun i => (q.vars i).getD { type := .Tint }
  let cls := fun i => classOf (var i) ((q.costs i).getD {})
  (l < r && cls l == cls r && register (var l) && register (var r) &&
    !((var l).fixed.isSome && (var r).fixed.isSome)) && (allowed c (var l) && allowed c (var r))

def pairsAt (c : AllocationContext) (q : Input) (l : Nat) : List (Nat × Nat) :=
  (((q.preferences l).getD {}).toList.filter (accept c q l)).map (l, ·)

def pairs (c : AllocationContext) (q : Input) (g : Interference) : List (Nat × Nat) :=
  g.present.toList.flatMap (pairsAt c q)

def recordFull (s : ColoringState) (p : Nat × Nat) : ColoringState :=
  recordIn s (record p ⟨s.moves, s.nodeMoves, s.workMoves⟩)

private theorem addMoves_eq (c : AllocationContext) (f : XFunction) (g : Interference)
    (l : Nat) (s : ColoringState) :
    ColorWorkInit.addMoves c f g l s = (pairsAt c (input f g) l).foldl recordFull s := by
  let base := fun r => decide (l < r) && nodeClass f g l == nodeClass f g r &&
      registerNode f l && registerNode f r && !(precolored f l && precolored f r)
  let yes := fun r => allowed c (variableInfo f l) && allowed c (variableInfo f r)
  let go := fun r (st : ColoringState) => (if base r then
    if yes r then pure (.yield (recordFull st (l,r))) else pure (.yield st)
    else pure (.yield st) : Id (ForInStep ColoringState))
  let xs := (g.preferences[l]?.getD {}).toList
  change Id.run (forIn xs s go) = _
  have eq : go = fun r st => pure (ForInStep.yield
      (if accept c (input f g) l r then recordFull st (l,r) else st)) := by
    funext r st
    change (if base r then _ else _) = (pure (ForInStep.yield
      (if base r && yes r then recordFull st (l,r) else st)) : Id _)
    cases hb : base r <;> cases hy : yes r <;> simp [hb, hy]
  rw [eq, List.forIn_pure_yield_eq_foldl]
  simp only [pairsAt, List.foldl_map, List.foldl_filter]
  rfl

theorem moves_eq (c : AllocationContext) (f : XFunction) (g : Interference) (s : ColoringState) :
    ColorWorkInit.moves c f g s = (pairs c (input f g) g).foldl recordFull s := by
  unfold ColorWorkInit.moves pairs
  simp only [List.foldl_flatMap, addMoves_eq, List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl

end NautyVerified.Build.ColorWorkSeed
