import NautyVerified.Build.GraphActions
import Std.Data.TreeSet.Lemmas

namespace NautyVerified.Build.GraphStore

open CompCert4Lean Allocator Lib.Maps Foundation.Numbers.Rocq.Coq GraphActions X86.Machregs

private def key (i : Nat) := posOfNatDirect (i+1)

private theorem key_inj {i j : Nat} : key i = key j ↔ i = j := by
  constructor
  · intro h
    simpa [key, posToNat_posOfNatDirect] using congrArg posToNat h
  · rintro rfl; rfl

def read {α} (d : α) (m : PTree.tree α) (i : Nat) := (PTree.get (key i) m).getD d

def changeAt {α} (d : α) (m : PTree.tree α) (i : Nat) (f : α → α) :=
  PTree.set (key i) (f (read d m i)) m

def rows {α} (d : α) (n : Nat) (m : PTree.tree α) := Array.ofFn (n := n) (fun i => read d m i)

private theorem rows_change {α} (d : α) (n : Nat) (m : PTree.tree α) (i : Nat) (f : α → α) :
    rows d n (changeAt d m i f) = (rows d n m).modify i f := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_modify]
  simp only [rows, Array.getElem?_ofFn, changeAt, read, PTree.getSet_equation, key_inj]
  by_cases h : i = j <;> by_cases b : j < n <;> simp_all [eq_comm]

private theorem rows_set {α} (d : α) (n : Nat) (m : PTree.tree α) (i : Nat) (f : α → α) :
    rows d n (changeAt d m i f) = (rows d n m).set! i (f (((rows d n m)[i]?).getD d)) := by
  apply Array.ext_getElem?
  intro j
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp only [rows, Array.getElem?_ofFn, Array.size_ofFn, changeAt, read, PTree.getSet_equation, key_inj]
  by_cases h : i = j <;> by_cases b : j < n <;> simp_all [eq_comm]

structure Store where
  adjacency : PTree.tree IndexSet := .Empty
  preferences : PTree.tree IndexSet := .Empty
  costs : PTree.tree SpillCost := .Empty
  present : IndexSet := {}

def decode (n : Nat) (s : Store) : Interference :=
  ⟨rows {} n s.adjacency, rows {} n s.preferences, rows {} n s.costs, s.present⟩

def empty (n : Nat) : Interference :=
  ⟨Array.replicate n {}, Array.replicate n {}, Array.replicate n {}, {}⟩

private theorem rows_empty {α} (d : α) (n : Nat) : rows d n .Empty = Array.replicate n d := by
  apply Array.ext <;> simp [rows, read, PTree.get]

theorem empty_eq (n : Nat) : decode n {} = empty n := by simp [decode, empty, rows_empty]

private def updateCost (amount accesses : Nat) (unspillable stackOnly : Bool) (c : SpillCost) : SpillCost :=
  ⟨c.amount + amount, c.accesses + accesses, c.unspillable || unspillable, c.stackOnly || stackOnly⟩

def charge (xs : List Nat) (amount accesses : Nat) (unspillable stackOnly : Bool) (s : Store) :=
  xs.foldl (fun s i => { s with
    costs := changeAt {} s.costs i (updateCost amount accesses unspillable stackOnly),
    present := s.present.insert i }) s

private def twice (m : PTree.tree IndexSet) (i j : Nat) :=
  changeAt {} (changeAt {} m i (·.insert j)) j (·.insert i)

def preference (i j : Nat) (s : Store) : Store :=
  let s := { s with present := (s.present.insert i).insert j }
  if i == j then s else { s with preferences := twice s.preferences i j }

def edge (i j : Nat) (s : Store) : Store :=
  let s := { s with present := s.present.insert j }
  if i == j then s else { s with adjacency := twice s.adjacency i j }

private theorem twice_set (n : Nat) (m : PTree.tree IndexSet) (i j : Nat) (h : i ≠ j) :
    rows {} n (twice m i j) =
      ((rows {} n m).set! i (((rows {} n m)[i]?.getD {}).insert j)).set! j
        (((rows {} n m)[j]?.getD {}).insert i) := by
  unfold twice
  rw [rows_set, rows_set]
  congr 1
  simp [h]

private theorem edge_eq (n i j : Nat) (s : Store) :
    decode n (edge i j s) = graphEdgeFromTouched i j (decode n s) := by
  by_cases h : i = j
  · simp [edge, graphEdgeFromTouched, graphTouch, h, decode]
  · simp only [edge, graphEdgeFromTouched, graphTouch, decode, beq_iff_eq, h, ite_false]
    split
    · simp [twice, rows_change]
    · simp [twice_set _ _ i j h]

def live (i : Nat) (l : IndexSet) (s : Store) : Store :=
  l.toList.foldl (fun s j => edge i j s) { s with present := s.present.insert i }

private theorem live_eq (n i : Nat) (l : IndexSet) (s : Store) :
    decode n (live i l s) = graphLive i l (decode n s) := by
  unfold live graphLive
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  exact fold_map _ _ _ (fun x j => edge_eq n i j x) _

def operations : Ops Store where
  charge := charge
  preference := preference
  live := live
  pairwise xs s := xs.foldl (fun s i => live i (setOfList xs) s) s
  destroyed rs l s := rs.foldl (fun s r => live (machineIndex r) l s) s

theorem hom (n : Nat) : Hom operations production (decode n) where
  charge xs amt ac u st s := by
    apply fold_map xs
    intro x i
    simp [decode, rows_set, updateCost]
  pref i j s := by
    change decode n (preference i j s) = graphPreference i j (decode n s)
    by_cases h : i = j <;> simp [h, preference, graphPreference, graphTouch, decode, twice, rows_change]
  live i l s := live_eq n i l s
  pairwise xs s := fold_map xs _ _ (fun x i => live_eq n i _ x) s
  destroyed rs l s := fold_map rs _ _ (fun x r => live_eq n (machineIndex r) l x) s

end NautyVerified.Build.GraphStore
