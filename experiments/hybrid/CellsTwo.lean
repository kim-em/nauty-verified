import CellsCount

set_option linter.deprecated false

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

/-! ## The two-valued split: model facts -/

/-- With every count in `{v, v + 1}`, the two multiplicities add up to the length. -/
theorem occ_two (f : Nat → Int) (v i k : Nat)
    (h : ∀ j, i ≤ j → j < i + k → (f j).toNat = v ∨ (f j).toNat = v + 1) :
    occ f v i k + occ f (v + 1) i k = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [occ]
    have := ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))
    rcases h i (Nat.le_refl _) (by omega) with e | e <;> simp [e] <;> omega

/-- One more element of the sum `Σ (count - v)`. -/
theorem occ_snoc (f : Nat → Int) (v i k : Nat) :
    occ f v i (k + 1) = occ f v i k + (if (f (i + k)).toNat = v then 1 else 0) := by
  rw [occ_append]; simp [occ]

theorem occ_zero (f : Nat → Int) (v i k : Nat) (h : ∀ j, i ≤ j → j < i + k → (f j).toNat ≠ v) :
    occ f v i k = 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [occ, if_neg (h i (Nat.le_refl _) (by omega))]
    simpa using ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))

/-- `.Ltwo`'s two stores are the zero and fill loops' image. -/
theorem fill_two (cnt b : Nat → Int) (cell1 cell2 lo : Nat) (hc : cell1 ≤ cell2)
    (h : ∀ j, cell1 ≤ j → j ≤ cell2 → (cnt j).toNat = lo ∨ (cnt j).toNat = lo + 1) :
    fill cnt (zero b (lo + 1 + 1 - lo) lo) (cell2 + 1 - cell1) cell1 =
      upd (upd b lo ((cell2 + 1 - cell1 - N cnt cell1 cell2 (lo + 1) : Nat) : Int)) (lo + 1)
        (N cnt cell1 cell2 (lo + 1) : Int) := by
  have h2 := occ_two cnt lo cell1 (cell2 + 1 - cell1) (fun j h1 h2 => h j h1 (by omega))
  funext v
  rw [fill_eq, zero_eq]
  simp only [upd, N]
  by_cases e1 : v = lo + 1
  · subst e1; simp [show (1 < lo + 1 + 1 - lo) by omega]
  · by_cases e0 : v = lo
    · subst e0; simp; omega
    · simp only [e1, e0, ↓reduceIte]
      rw [if_neg (by omega)]
      have : occ cnt v cell1 (cell2 + 1 - cell1) = 0 :=
        occ_zero cnt v cell1 _ fun j h1 h2 => by rcases h j h1 (by omega) with e | e <;> omega
      omega

/-- The placement only moves the two buckets it uses. -/
theorem place_other (cnt lab : Nat → Int) (lo v : Nat) (hv0 : v ≠ lo) (hv1 : v ≠ lo + 1) :
    ∀ (k i : Nat) (bk wp : Nat → Int),
      (∀ j, i ≤ j → j < i + k → (cnt j).toNat = lo ∨ (cnt j).toNat = lo + 1) →
      (place cnt lab k i bk wp).1 v = bk v
  | 0, i, bk, wp, _ => rfl
  | k + 1, i, bk, wp, h => by
    simp only [place]
    rw [place_other cnt lab lo v hv0 hv1 k (i + 1) _ _ (fun j h1 h2 => h j (by omega) (by omega))]
    rcases h i (Nat.le_refl _) (by omega) with e | e <;> simp [upd, e] <;> omega

end NautyVerified.Hybrid.CellsAsm
