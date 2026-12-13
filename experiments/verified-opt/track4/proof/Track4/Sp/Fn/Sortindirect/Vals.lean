import Track4.Sp.Fn.Sortindirect.Inv

/-!
# `sortindirect`: the array at a cut point holds only entries of the original segment

`Par.Out a stk` determines `a` only through the final array, so the bounds on the entries of
`a` inside `[start, start + len)` (needed for the key loads `y[x[i]]`) come from the fact that
the remaining `bodyS` steps permute `a` and fix it outside the segment (`iterF_perm`), and that
the final array's segment is a permutation of `X`'s (`indirect_segment`).
-/

namespace Track4.Sp.Fn.Sortindirect

open Track4.Sp.Fn.SortMath
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

/-- The remaining steps of the stack loop permute the array and fix it outside `[lo, hi)`. -/
theorem iterF_perm (y : Array Nat) (N lo hi : Nat) : ∀ (F : Nat) (a : Array Nat)
    (stk : List (Nat × Nat)), SInv N lo hi (a, stk) →
    (iterF (bodyS y) F (a, stk)).1.toList.Perm a.toList ∧
      ∀ q, q < lo ∨ hi ≤ q → (iterF (bodyS y) F (a, stk)).1[q]! = a[q]!
  | 0, a, stk, _ => ⟨List.Perm.refl _, fun _ _ => rfl⟩
  | F + 1, a, [], _ => by
    rw [iterF_done (bodyS_nil y a)]
    exact ⟨List.Perm.refl _, fun _ _ => rfl⟩
  | F + 1, a, (s, size) :: rest, ⟨h1, h2, h3⟩ => by
    have hs := h3 (s, size) (by simp)
    simp only at hs
    have hr : ∀ p ∈ rest, 1 < p.2 ∧ lo ≤ p.1 ∧ p.1 + p.2 ≤ hi := fun p hp => h3 p (by simp [hp])
    by_cases hsz : size < 11
    · rw [iterF_yield (bodyS_ins y a s size rest hsz)]
      have ih := iterF_perm y N lo hi F (insertion a y s size) rest
        ⟨by simp only; rw [insertion_size]; exact h1, h2, hr⟩
      refine ⟨ih.1.trans (insertion_perm a y s size (by simp only at h1; omega)), fun q hq => ?_⟩
      rw [ih.2 q hq, insertion_outside a y s size q (by omega)]
    · have hpp := partition_proper a y s size (by simp only at h1; omega) (by omega)
      rw [iterF_yield (bodyS_part y a s size rest (by omega))]
      have ih := iterF_perm y N lo hi F (partition a y s size).1
        (children s size (partition a y s size).2.1 (partition a y s size).2.2 rest)
        ⟨by simp only; rw [partition_size]; exact h1, h2,
          children_inv hs.2.1 hs.2.2 (by omega) (by omega) hr⟩
      refine ⟨ih.1.trans (partition_perm a y s size), fun q hq => ?_⟩
      rw [ih.2 q hq, hpp.2 q (by omega)]

/-- An entry of the segment at a cut point is an entry of the original segment. -/
theorem outer_mem {X Y : Array Nat} {start len : Nat} (hb : start + len ≤ X.size)
    {a : Array Nat} {stk : List (Nat × Nat)}
    (h : Outer X.size start (start + len) len Y (indirect X Y start len) a stk) :
    ∀ i, start ≤ i → i < start + len → ∃ r, start ≤ r ∧ r < start + len ∧ a[i]! = X[r]! := by
  obtain ⟨F, hF, -, hS, -⟩ := h
  have hp := iterF_perm Y X.size start (start + len) F a stk hS
  rw [hF] at hp
  have ha : a.size = X.size := hS.1
  have s1 := segment_perm (a := a) (b := indirect X Y start len) ⟨by omega, by omega⟩ hp.1 hp.2
  have s2 := indirect_segment X Y start len hb
  intro i hi1 hi2
  exact segment_mem (by omega) (s1.symm.trans s2) ⟨hi1, hi2⟩

/-- The entries of the segment at a cut point are valid indices into `Y`. -/
theorem out_vals {P : Par} (hok : P.Ok) {a : Array Nat} {stk : List (Nat × Nat)} (h : P.Out a stk) :
    ∀ i, P.start ≤ i → i < P.start + P.len → a[i]! < P.Y.size := by
  intro i hi1 hi2
  obtain ⟨r, hr1, hr2, e⟩ := outer_mem hok.1 h i hi1 hi2
  rw [e]
  exact hok.2.2.1 r hr1 hr2

end Track4.Sp.Fn.Sortindirect
