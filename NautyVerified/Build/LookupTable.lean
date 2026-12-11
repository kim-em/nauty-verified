import Lean.Data.RArray

namespace NautyVerified.Build.LookupTable

open Lean

def values {α : Type} (get : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | n+1, start => get start :: values get n (start+1)

theorem values_get {α : Type} (get : Nat → α) (n start i : Nat) :
    (values get n start)[i]? = if i < n then some (get (start+i)) else none := by
  induction n generalizing start i with
  | zero => simp [values]
  | succ n ih =>
    cases i with
    | zero => simp [values]
    | succ i => simp [values, ih, Nat.add_assoc, Nat.add_comm 1 i]

def read {α : Type} (n : Nat) (t : RArray α) (i : Nat) : Option α :=
  if i < n then some (t.getImpl i) else none

theorem read_eq {α : Type} (a : Array α) (n : Nat) (t : RArray α)
    (h : a.toList = values t.getImpl n 0) : (fun i => a[i]?) = read n t := by
  funext i
  rw [← Array.getElem?_toList, h]
  simp [values_get, read]

end NautyVerified.Build.LookupTable
