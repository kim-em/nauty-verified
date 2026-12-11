import NautyVerified.Build.ColorWorkDegrees

namespace NautyVerified.Build.ColorWorkQueues
open CompCert4Lean Allocator ColorWorkSeed ColorWorkDegrees

structure Queues where
  simplify : IndexSet := {}
  freeze : IndexSet := {}
  spill : IndexSet := {}
  deriving Lean.ToExpr

def current (s : ColoringState) : Queues := ⟨s.simplify, s.freeze, s.spill⟩

def install (s : ColoringState) (q : Queues) : ColoringState :=
  { s with simplify := q.simplify, freeze := q.freeze, spill := q.spill }

def capacity (c : AllocationContext) (k : Nat) :=
  if k == 2 then 0 else if c.reserved.isEmpty then
    if k == 0 then integerPreferred.length + integerRemaining.length else floatRegisters.length
  else
    let ok := fun r => !c.reserved.any (regEqual r)
    if k == 0 then integerPreferred.countP ok + integerRemaining.countP ok else floatRegisters.countP ok

inductive Bucket where | inactive | spill | freeze | simplify
  deriving Lean.ToExpr

def bucket (active : IndexSet) (degree capacity : Nat → Nat) (moves : Nat → Bool) (i : Nat) :=
  if !active.contains i then Bucket.inactive
  else if degree i >= capacity i then .spill
  else if moves i then .freeze else .simplify

def update (b : Bucket) (i : Nat) (q : Queues) : Queues :=
  match b with
  | .inactive => ⟨q.simplify.erase i, q.freeze.erase i, q.spill.erase i⟩
  | .spill => ⟨q.simplify.erase i, q.freeze.erase i, q.spill.insert i⟩
  | .freeze => ⟨q.simplify.erase i, q.freeze.insert i, q.spill.erase i⟩
  | .simplify => ⟨q.simplify.insert i, q.freeze.erase i, q.spill.erase i⟩

def atNode (c : AllocationContext) (f : XFunction) (s : ColoringState) :=
  bucket s.active (degree f s) (nodeCapacity c f s) (hasPendingMoves s)

private theorem classify_eq (c : AllocationContext) (f : XFunction) (s : ColoringState)
    (q : Queues) (i : Nat) :
    classify c f i (install s q) = install s (update (atNode c f s i) i q) := by
  unfold classify atNode bucket
  simp only [IndexSetCache.contains_eq]
  change (if !s.active.contains i then _ else if degree f s i >= nodeCapacity c f s i then _
    else if hasPendingMoves s i then _ else _) = _
  cases s.active.contains i <;> by_cases h : degree f s i >= nodeCapacity c f s i <;>
    cases hasPendingMoves s i <;> simp [h, install, update]

def run (b : Nat → Bucket) (is : IndexSet) (q : Queues) :=
  is.foldl (fun st i => update (b i) i st) q

theorem refresh_eq (c : AllocationContext) (f : XFunction) (s : ColoringState) (is : IndexSet) :
    refreshNodes c f is s = install s (run (atNode c f s) is (current s)) := by
  unfold refreshNodes run
  rw [Std.TreeSet.foldl_eq_foldl_toList, Std.TreeSet.foldl_eq_foldl_toList]
  generalize is.toList = xs
  suffices ∀ q, xs.foldl (fun st i => classify c f i st) (install s q) =
      install s (xs.foldl (fun st i => update (atNode c f s i) i st) q) from this (current s)
  induction xs with
  | nil => intro; rfl
  | cons i xs ih => intro q; simp only [List.foldl_cons, classify_eq, ih]

def lookupNode (c : AllocationContext) (f : XFunction) (s : ColoringState) (q : Input)
    (d : Nat → Option Nat) (nd : Nat → Option IndexSet) :=
  bucket s.active (fun i => (d i).getD (uncachedDegree f s i))
    (fun i => capacity c (classAt q i))
    (fun i => ((nd i).getD {}).any fun k => s.workMoves.contains k || s.activeMoves.contains k)

theorem atNode_eq (c : AllocationContext) (f : XFunction) (s : ColoringState) (q : Input)
    (hq : input f s.graph = q) (d : Nat → Option Nat) (hd : (fun i => s.degrees[i]?) = d)
    (nd : Nat → Option IndexSet) (hn : (fun i => s.nodeMoves[i]?) = nd) :
    atNode c f s = lookupNode c f s q d nd := by
  subst q d nd
  unfold atNode lookupNode
  congr 1
  funext i
  unfold degree
  dsimp only
  cases s.degrees[i]? <;> rfl

end NautyVerified.Build.ColorWorkQueues
