import Track4.Sp.Fn.SortMath

/-!
# The partition loop and the block swaps, step by step (machine-independent)

The template's partition loop is one `for (;;)` with the two scans inside; gcc interleaves them.
For the machine proof the model's `iterF (bodyP y v len) g` is cut at the two scan heads:

* `contL g f (x, a, b) c d`: the rest of the partition loop from inside the left scan (fuel `f`
  left in this pass's left scan, `g` passes left in the outer loop);
* `contR g x a b c d f`: from inside the right scan.

`passes_unfold` enters a pass, `contL_*` / `contR_*` are one machine step each, `passes_stop` is
the exit with `c ≤ b`. Cursors are the model's: `c`, `d` exclusive (the C pointers `xc`, `xd` are
`x0 + c - 1`, `x0 + d - 1`).

`swapRun_succ`, `swapRun_add` (chunking) and `swapRun_get` (the pointwise value of a run whose two
blocks are disjoint, used for the 4-wide and 2-wide SSE chunks with distance `≥ 4`).
-/

namespace Track4.Sp.Fn.SortMath

open Hex.GraphIso.Nauty.Sparse Hex.GraphIso.Nauty.Sparse.Sort NautyVerified.Spec.SortC

/-! ## Partition passes -/

/-- The rest of the partition loop from inside the right scan of a pass. -/
def contR (y : Array Nat) (v len g : Nat) (x : Array Nat) (a b c d f : Nat) :
    Array Nat × Nat × Nat × Nat × Nat :=
  let r := iterF (bodyR y v b) f (x, c, d)
  if b ≥ r.2.1 then (r.1, a, b, r.2.1, r.2.2)
  else iterF (bodyP y v len) (g - 1) (r.1.swapIfInBounds b (r.2.1 - 1), a, b + 1, r.2.1 - 1, r.2.2)

/-- The rest of the partition loop from inside the left scan of a pass. -/
def contL (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat) :
    Array Nat × Nat × Nat × Nat × Nat :=
  let l := iterF (bodyL y v c) f (x, a, b)
  contR y v len g l.1 l.2.1 l.2.2 c d len

theorem passes_unfold (y : Array Nat) (v len g : Nat) (x : Array Nat) (a b c d : Nat) :
    iterF (bodyP y v len) (g + 1) (x, a, b, c, d) = contL y v len (g + 1) len x a b c d := by
  simp only [iterF, bodyP, contL, contR, Nat.add_sub_cancel]
  generalize iterF (bodyL y v c) len (x, a, b) = l
  generalize iterF (bodyR y v l.2.2) len (l.1, c, d) = r
  by_cases h : l.2.2 ≥ r.2.1
  · simp only [h, if_true]
  · simp only [h, if_false]

theorem passes_stop (y : Array Nat) (v len g : Nat) (x : Array Nat) (a b c d : Nat) (h : c ≤ b) :
    iterF (bodyP y v len) (g + 1) (x, a, b, c, d) = (x, a, b, c, d) := by
  rw [passes_unfold]
  simp only [contL, contR, scanL_stop y v c x a b h, scanR_stop y v b x c d h]
  rw [if_pos h]

theorem contL_lt (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat) (hb : b < c)
    (hk : y[x[b]!]! < v) :
    contL y v len g (f + 1) x a b c d = contL y v len g f x a (b + 1) c d := by
  have h1 : (decide (b ≥ c) || decide (y[x[b]!]! > v)) = false := by simp; omega
  have h2 : (y[x[b]!]! == v) = false := by simp; omega
  simp only [contL, iterF, bodyL, h1, h2, Bool.false_eq_true, ite_false]

theorem contL_eq (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat) (hb : b < c)
    (hk : y[x[b]!]! = v) :
    contL y v len g (f + 1) x a b c d =
      contL y v len g f (x.swapIfInBounds a b) (a + 1) (b + 1) c d := by
  have h1 : (decide (b ≥ c) || decide (y[x[b]!]! > v)) = false := by simp; omega
  have h2 : (y[x[b]!]! == v) = true := by simp; omega
  simp only [contL, iterF, bodyL, h1, h2, Bool.false_eq_true, ite_false, ite_true]

/-- The left scan stops at a key above the pivot. -/
theorem contL_gt (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat)
    (hk : v < y[x[b]!]!) :
    contL y v len g f x a b c d = contR y v len g x a b c d len := by
  cases f with
  | zero => rfl
  | succ f =>
    have h1 : (decide (b ≥ c) || decide (y[x[b]!]! > v)) = true := by simp; omega
    simp only [contL, iterF, bodyL, h1, ite_true]

/-- The left scan stops at the right cursor. -/
theorem contL_stop (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat) (h : c ≤ b) :
    contL y v len g f x a b c d = contR y v len g x a b c d len := by
  simp only [contL, scanL_stop y v c x a b h]

theorem contR_gt (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat) (hb : b < c)
    (hk : v < y[x[c - 1]!]!) :
    contR y v len g x a b c d (f + 1) = contR y v len g x a b (c - 1) d f := by
  have h1 : (decide (c ≤ b) || decide (y[x[c - 1]!]! < v)) = false := by simp; omega
  have h2 : (y[x[c - 1]!]! == v) = false := by simp; omega
  simp only [contR, iterF, bodyR, h1, h2, Bool.false_eq_true, ite_false]

theorem contR_eq (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat) (hb : b < c)
    (hk : y[x[c - 1]!]! = v) :
    contR y v len g x a b c d (f + 1) =
      contR y v len g (x.swapIfInBounds (c - 1) (d - 1)) a b (c - 1) (d - 1) f := by
  have h1 : (decide (c ≤ b) || decide (y[x[c - 1]!]! < v)) = false := by simp; omega
  have h2 : (y[x[c - 1]!]! == v) = true := by simp; omega
  simp only [contR, iterF, bodyR, h1, h2, Bool.false_eq_true, ite_false, ite_true]

/-- The right scan stops at a key below the pivot: swap and start the next pass. -/
theorem contR_lt (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat) (hb : b < c)
    (hk : y[x[c - 1]!]! < v) :
    contR y v len g x a b c d f =
      iterF (bodyP y v len) (g - 1) (x.swapIfInBounds b (c - 1), a, b + 1, c - 1, d) := by
  cases f with
  | zero =>
    simp only [contR, iterF]
    simp only [ge_iff_le, Nat.not_le.mpr hb, if_false]
  | succ f =>
    have h1 : (decide (c ≤ b) || decide (y[x[c - 1]!]! < v)) = true := by simp; omega
    simp only [contR, iterF, bodyR, h1, ite_true]
    simp only [ge_iff_le, Nat.not_le.mpr hb, if_false]

/-- The right scan stops at the left cursor: the partition loop is over. -/
theorem contR_stop (y : Array Nat) (v len g f : Nat) (x : Array Nat) (a b c d : Nat) (h : c ≤ b) :
    contR y v len g x a b c d f = (x, a, b, c, d) := by
  simp only [contR, scanR_stop y v b x c d h]
  rw [if_pos h]

/-! ## Block swaps -/

theorem swapRun_succ (p q k : Nat) (x : Array Nat) :
    swapRun p q (k + 1) x = (swapRun p q k x).swapIfInBounds (p + k) (q + k) := by
  simp only [swapRun, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp

theorem swapRun_zero (p q : Nat) (x : Array Nat) : swapRun p q 0 x = x := rfl

theorem swapRun_add (p q k m : Nat) (x : Array Nat) :
    swapRun p q (k + m) x = swapRun (p + k) (q + k) m (swapRun p q k x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, swapRun_succ, ih, swapRun_succ, Nat.add_assoc, Nat.add_assoc]

theorem swapRun_size (p q k : Nat) (x : Array Nat) : (swapRun p q k x).size = x.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [swapRun_succ, Array.size_swapIfInBounds, ih]

/-- A run whose blocks `[p, p + k)` and `[q, q + k)` are disjoint and in bounds, pointwise. -/
theorem swapRun_get (p q k : Nat) (x : Array Nat) (hd : p + k ≤ q ∨ q + k ≤ p)
    (hp : p + k ≤ x.size) (hq : q + k ≤ x.size) (j : Nat) :
    (swapRun p q k x)[j]! =
      if p ≤ j ∧ j < p + k then x[q + (j - p)]! else if q ≤ j ∧ j < q + k then x[p + (j - q)]!
      else x[j]! := by
  induction k generalizing j with
  | zero => rw [swapRun_zero, if_neg (by omega), if_neg (by omega)]
  | succ k ih =>
    have ih' := fun j => ih (by omega) (by omega) (by omega) j
    rw [swapRun_succ]
    have hs := swapRun_size p q k x
    by_cases hj : j < x.size
    · rw [get_swap _ _ _ _ (by omega) (by omega) (by omega)]
      simp only [ih']
      repeat' split
      all_goals first | omega | rfl | (congr 1; omega)
    · rw [getElem!_neg _ j (by simp [hs, hj]), getElem!_neg _ j hj]
      rw [if_neg (by omega), if_neg (by omega)]

end Track4.Sp.Fn.SortMath
