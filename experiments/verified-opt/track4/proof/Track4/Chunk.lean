import Kraken.X64.OmniSemantics

/-!
# Proofs about one chunk of a program

A whole program is a concatenation of chunks, one per function (or group of functions), and
each chunk uses only its own labels. Kraken's `Eventually.append_left` and `append_right`
transfer a proof about a chunk, under the layout the whole program induces on it, to the whole
program. This file relates the chunk's addresses to the whole program's.
-/

namespace Track4

open Kraken (Layout WellFormedLayout)

variable {I C : Type}

theorem sizeBefore_append_left (p₁ p₂ : Kraken.Program I C) [l : Layout (p₁ ++ p₂)] {k : Nat}
    (hk : k ≤ p₁.length) :
    (@Kraken.Layout.apply _ _ p₁ (l.take p₁)).sizeBefore k =
      (@Kraken.Layout.apply _ _ (p₁ ++ p₂) l).sizeBefore k := by
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  congr 1
  rw [List.mapIdx_append, List.take_append_of_le_length (by simpa using hk)]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  simp only [List.getElem_take, List.getElem_mapIdx]
  simp only [List.length_take, List.length_mapIdx] at h1
  rw [Kraken.Layout.size_take p₁ (by omega)]

theorem sizeBefore_append_right (p₁ p₂ : Kraken.Program I C) [l : Layout (p₁ ++ p₂)] (k : Nat) :
    (@Kraken.Layout.apply _ _ (p₁ ++ p₂) l).sizeBefore (p₁.length + k) =
      (@Kraken.Layout.apply _ _ (p₁ ++ p₂) l).sizeBefore p₁.length +
      (@Kraken.Layout.apply _ _ p₂ (l.drop p₁)).sizeBefore k := by
  rw [Kraken.Executable.sizeBefore_add]
  congr 1
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  congr 1
  rw [List.mapIdx_append, List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le
    (by simp), List.nil_append]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  simp only [Kraken.Layout.size_drop]

theorem addrOf_append_left (p₁ p₂ : Kraken.Program I C) [l : Layout (p₁ ++ p₂)] {k : Nat}
    (hk : k ≤ p₁.length) :
    (@Kraken.Layout.apply _ _ p₁ (l.take p₁)).addrOf k =
      (@Kraken.Layout.apply _ _ (p₁ ++ p₂) l).addrOf k := by
  simp only [Kraken.Executable.addrOf, sizeBefore_append_left p₁ p₂ hk]
  rfl

theorem addrOf_append_right (p₁ p₂ : Kraken.Program I C) [l : Layout (p₁ ++ p₂)] (k : Nat) :
    (@Kraken.Layout.apply _ _ p₂ (l.drop p₁)).addrOf k =
      (@Kraken.Layout.apply _ _ (p₁ ++ p₂) l).addrOf (p₁.length + k) := by
  simp only [Kraken.Executable.addrOf, sizeBefore_append_right p₁ p₂ k]
  have : (@Kraken.Layout.apply _ _ p₂ (l.drop p₁)).startAddr =
      l.start + .ofNat ((p₁.mapIdx fun i _ => l.size i).sum) := rfl
  have hA : (p₁.mapIdx fun i _ => l.size i).sum =
      (@Kraken.Layout.apply _ _ (p₁ ++ p₂) l).sizeBefore p₁.length := by
    rw [← sizeBefore_append_left p₁ p₂ (Nat.le_refl _)]
    simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
    rw [List.take_of_length_le (by simp)]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.length_mapIdx] at h1
    simp [Kraken.Layout.size_take p₁ h1]
  rw [this, hA, Int64.ofNat_add, Int64.add_assoc]
  rfl

end Track4
