import NautyVerified.Proofs.Sparse.Refine.Trivial.Model

/-!
# The pure partition and write-back of a touched cell

`partAt` (the partition of a touched cell by `partStep`) and `revAt` (the
write-back of its hit vertices by `revStep`) with their size and range
invariants, kept from the removed Clight proofs of `refine_sg`'s trivial pass
for the model `CellModel.lean`.
-/

namespace NautyVerified.Proofs.Sparse.Refine.Trivial

open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

variable {n : Nat}

theorem push_lt (a : Array Nat) (x i : Nat) (h : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i h]; simp [Array.getElem_push, h]

theorem push_size (a : Array Nat) (x : Nat) : (a.push x)[a.size]! = x := by simp

/-- The partition after `q` positions. -/
abbrev partAt (vm : Array Nat) (stamp first : Nat) (lab : Array Nat) (q : Nat) :
    Array Nat × Nat × Array Nat :=
  (List.range' first q).foldl (partStep vm stamp) (lab, first, #[])

theorem partAt_succ (vm : Array Nat) (stamp first : Nat) (lab : Array Nat) (q : Nat) :
    partAt vm stamp first lab (q + 1) = partStep vm stamp (partAt vm stamp first lab q) (first + q) := by
  simp only [partAt, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_mul]

/-- The partition keeps the array's size and range, packs below the cursor,
and collects the rest. -/
theorem partAt_inv (vm : Array Nat) (stamp first : Nat) (lab : Array Nat) (hn : lab.size = n)
    (hb : ∀ i < n, lab[i]! < n) : ∀ q, first + q ≤ n →
    (partAt vm stamp first lab q).1.size = n ∧
      (∀ i < n, (partAt vm stamp first lab q).1[i]! < n) ∧
      (partAt vm stamp first lab q).2.1 + (partAt vm stamp first lab q).2.2.size = first + q ∧
      (∀ i < (partAt vm stamp first lab q).2.2.size, (partAt vm stamp first lab q).2.2[i]! < n) ∧
      (∀ i, first + q ≤ i → (partAt vm stamp first lab q).1[i]! = lab[i]!)
  | 0, _ => ⟨hn, hb, by simp [partAt], by simp [partAt], fun _ _ => rfl⟩
  | q + 1, hq => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := partAt_inv vm stamp first lab hn hb q (by omega)
    rw [partAt_succ]
    generalize partAt vm stamp first lab q = p at h1 h2 h3 h4 h5
    have hj : p.1[first + q]! < n := h2 _ (by omega)
    unfold partStep
    split
    · refine ⟨h1, h2, by simp; omega, fun i hi => ?_, fun i hi => h5 i (by omega)⟩
      simp only [Array.size_push] at hi
      by_cases he : i = p.2.2.size
      · subst he; rw [push_size]; exact hj
      · rw [push_lt _ _ _ (by omega)]; exact h4 i (by omega)
    · refine ⟨by simp [h1], fun i hi => ?_, by simp; omega, h4, fun i hi => ?_⟩
      · by_cases he : i = p.2.1
        · subst he; rw [Array.getElem!_set!_self _ _ _ (by omega)]; exact hj
        · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm he)]; exact h2 i hi
      · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]; exact h5 i (by omega)

/-- The write-back after `q` vertices. -/
abbrev revAt (v2 : Nat) (hit lab starts : Array Nat) (q : Nat) : Array Nat × Array Nat × Nat :=
  (List.range' 0 q).foldl (revStep v2 hit) (lab, starts, v2)

theorem revAt_succ (v2 : Nat) (hit lab starts : Array Nat) (q : Nat) :
    revAt v2 hit lab starts (q + 1) = revStep v2 hit (revAt v2 hit lab starts q) q := by
  simp only [revAt, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_mul, Nat.zero_add]

theorem revAt_inv (v2 : Nat) (hit lab starts : Array Nat) (hl : lab.size = n) (hs : starts.size = n) :
    ∀ q, (revAt v2 hit lab starts q).1.size = n ∧ (revAt v2 hit lab starts q).2.1.size = n ∧
      (revAt v2 hit lab starts q).2.2 = v2 + q
  | 0 => ⟨hl, hs, rfl⟩
  | q + 1 => by
    obtain ⟨h1, h2, h3⟩ := revAt_inv v2 hit lab starts hl hs q
    rw [revAt_succ]
    simp only [revStep, Array.size_set!, h1, h2, h3]
    exact ⟨True.intro, True.intro, by omega⟩

end NautyVerified.Proofs.Sparse.Refine.Trivial
