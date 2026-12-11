import NautyVerified.Build.AllocationIndex
import Std.Data.TreeMap.Lemmas
import Init.Data.Array.Lemmas

namespace NautyVerified.Build.ColorWorkVector

/-- A fixed-size array with an immutable initial table and a sparse map of writes. -/
structure Vec (α : Type) where
  size : Nat
  base : Nat → α
  updates : Std.TreeMap Nat α := {}

def Vec.at (v : Vec α) (i : Nat) : α :=
  v.updates[i]?.getD (v.base i)

def Vec.read (v : Vec α) (i : Nat) : Option α :=
  if i < v.size then some (v.at i) else none

def Vec.array (v : Vec α) : Array α := Array.ofFn (fun i : Fin v.size => v.at i)

def Vec.write (v : Vec α) (i : Nat) (x : α) : Vec α :=
  { v with updates := v.updates.insert i x }

@[simp] theorem size_array (v : Vec α) : v.array.size = v.size := by simp [Vec.array]
@[simp] theorem get_array (v : Vec α) (i : Nat) : v.array[i]? = v.read i := by
  by_cases h : i < v.size <;> simp [Vec.array, Vec.read, h]

theorem set_array (v : Vec α) (i : Nat) (x : α) : v.array.set! i x = (v.write i x).array := by
  apply Array.ext
  · simp [Vec.write]
  · intro j h₁ h₂
    have hj : j < v.array.size := by simpa using h₁
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hj]
    by_cases eq : i = j <;> simp [Vec.array, Vec.at, Vec.write, Std.TreeMap.getElem?_insert, eq]

def Vec.modify (v : Vec α) (i : Nat) (f : α → α) : Vec α := v.write i (f (v.at i))

theorem modify_array (v : Vec α) (i : Nat) (f : α → α) :
    v.array.modify i f = (v.modify i f).array := by
  apply Array.ext
  · simp [Vec.modify, Vec.write]
  · intro j h₁ h₂
    simp only [Array.getElem_modify, Vec.modify, Vec.array, Array.getElem_ofFn, Vec.at, Vec.write,
      Std.TreeMap.getElem?_insert]
    by_cases eq : i = j
    · subst j; simp
    · simp [eq]

end NautyVerified.Build.ColorWorkVector
