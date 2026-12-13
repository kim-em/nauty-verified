import NautyVerified.Proofs.Sparse.RefineSg.HexBasic
import NautyVerified.Spec.SparseSort

/-!
# The model's `sortindirect` pieces against HexGraphIso's `Sort`

`LabRep lab x`: the model's `lab` holds the array `x`; `KeyRep y Y n`: the keys agree on
the vertices; `Bnd x n`: `x` holds vertices. `insSort_rep`: the model's insertion sort is
HexGraphIso's `Sort.insertion`. `med3_eq`, `pivot_rep`: the pivot.
-/

namespace NautyVerified.Sparse.RefineSg.SortRep

open NautyVerified.Sparse.RefineSg
open Hex.GraphIso.Nauty.Sparse.Sort (insertion median)
open NautyVerified.Spec.SortC (shift insStep insertion_eq)

/-- The model's `lab` holds `x`. -/
def LabRep (lab : Nat → Int) (x : Array Nat) : Prop := ∀ i < x.size, lab i = (x[i]! : Int)

/-- The keys agree on the vertices. -/
def KeyRep (y : Nat → Int) (Y : Array Nat) (n : Nat) : Prop := ∀ v < n, y v = (Y[v]! : Int)

/-- `x` holds vertices. -/
def Bnd (x : Array Nat) (n : Nat) : Prop := ∀ i < x.size, x[i]! < n

@[simp] theorem size_set (x : Array Nat) (i v : Nat) : (x.set! i v).size = x.size := by
  simp [Array.set!_eq_setIfInBounds]

theorem get_set (x : Array Nat) (i j v : Nat) (hi : i < x.size) :
    (x.set! i v)[j]! = if j = i then v else x[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < x.size
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos x j hj, Array.getElem_setIfInBounds]
    · by_cases e : j = i
      · subst e; simp
      · simp [e, Ne.symm e]
    · exact hj
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg x j hj, if_neg (by omega)]

theorem LabRep.set {lab : Nat → Int} {x : Array Nat} (h : LabRep lab x) {i : Nat} (hi : i < x.size)
    (v : Nat) : LabRep (upd lab i (v : Int)) (x.set! i v) := by
  intro j hj
  rw [size_set] at hj
  rw [get_set x i j v hi, upd_apply]
  split
  · rfl
  · exact h j hj

theorem Bnd.set {x : Array Nat} {n : Nat} (h : Bnd x n) {i v : Nat} (hi : i < x.size) (hv : v < n) :
    Bnd (x.set! i v) n := by
  intro j hj
  rw [size_set] at hj
  rw [get_set x i j v hi]
  split
  · exact hv
  · exact h j hj

theorem key_at {lab y : Nat → Int} {x Y : Array Nat} {n i : Nat} (hl : LabRep lab x) (hb : Bnd x n)
    (hk : KeyRep y Y n) (hi : i < x.size) : y (lab i).toNat = (Y[x[i]!]! : Int) := by
  rw [hl i hi, Int.toNat_natCast]
  exact hk _ (hb i hi)

/-- The insertion's inner loop, hole at `h`. -/
theorem insShift_rep {y : Nat → Int} {Y : Array Nat} {n : Nat} (hk : KeyRep y Y n) (x0 key : Nat) :
    ∀ (f h : Nat) (lab : Nat → Int) (x : Array Nat), LabRep lab x → Bnd x n → 1 ≤ h → h ≤ f →
      x0 + h < x.size →
      (insShift y x0 (key : Int) f h lab).1 = (shift Y x0 key h x).2 ∧
      LabRep (insShift y x0 (key : Int) f h lab).2 (shift Y x0 key h x).1 ∧
      Bnd (shift Y x0 key h x).1 n ∧ (shift Y x0 key h x).1.size = x.size
  | 0, h, _, _, _, _, h1, hf, _ => by omega
  | f + 1, h, lab, x, hl, hb, h1, hf, hs => by
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    have hkey : y (lab (x0 + (j + 1) - 1)).toNat = (Y[x[x0 + j]!]! : Int) := by
      rw [show x0 + (j + 1) - 1 = x0 + j by omega]; exact key_at hl hb hk (by omega)
    have hv : lab (x0 + (j + 1) - 1) = (x[x0 + j]! : Int) := by
      rw [show x0 + (j + 1) - 1 = x0 + j by omega]; exact hl _ (by omega)
    simp only [insShift, shift, hkey]
    by_cases hc : Y[x[x0 + j]!]! ≤ key
    · rw [if_neg (by omega), if_pos hc]
      exact ⟨rfl, hl, hb, rfl⟩
    · rw [if_pos (by omega), if_neg hc, hv]
      have hl' := hl.set (i := x0 + (j + 1)) (by omega) x[x0 + j]!
      have hb' := hb.set (i := x0 + (j + 1)) (by omega) (hb (x0 + j) (by omega))
      rw [show x0 + j + 1 = x0 + (j + 1) by omega]
      by_cases hj : j = 0
      · subst hj
        simp only [Nat.add_one_sub_one, ite_true, shift]
        exact ⟨by simp, hl', hb', by simp⟩
      · rw [if_neg (by omega), show j + 1 - 1 = j by omega]
        have := insShift_rep hk x0 key f j _ _ hl' hb' (by omega) (by omega) (by simp; omega)
        rw [size_set] at this
        exact this

theorem shift_le (Y : Array Nat) (s key : Nat) : ∀ h x, (shift Y s key h x).2 ≤ h
  | 0, _ => Nat.le_refl _
  | j + 1, x => by
    simp only [shift]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (shift_le Y s key j _)

/-- The insertion sort from `i`, at most `f` steps. -/
theorem insSort_rep {y : Nat → Int} {Y : Array Nat} {n : Nat} (hk : KeyRep y Y n) (x0 nn : Nat) :
    ∀ (f i : Nat) (lab : Nat → Int) (x : Array Nat), LabRep lab x → Bnd x n → 1 ≤ i →
      nn ≤ i + f → x0 + nn ≤ x.size →
      LabRep (insSort y x0 nn f i lab) ((List.range' i (nn - i)).foldl (insStep Y x0) x) ∧
      Bnd ((List.range' i (nn - i)).foldl (insStep Y x0) x) n ∧
      ((List.range' i (nn - i)).foldl (insStep Y x0) x).size = x.size
  | 0, i, lab, x, hl, hb, h1, hf, hs => by
    rw [show nn - i = 0 by omega]; simp only [insSort, List.range'_zero, List.foldl_nil]
    exact ⟨hl, hb, by simp⟩
  | f + 1, i, lab, x, hl, hb, h1, hf, hs => by
    simp only [insSort]
    by_cases hi : i < nn
    · rw [if_pos hi, show nn - i = (nn - (i + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]
      have ht : lab (x0 + i) = (x[x0 + i]! : Int) := hl _ (by omega)
      have hkt : y (lab (x0 + i)).toNat = (Y[x[x0 + i]!]! : Int) := key_at hl hb hk (by omega)
      rw [hkt]
      obtain ⟨e1, e2, e3, e4⟩ := insShift_rep hk x0 Y[x[x0 + i]!]! i i lab x hl hb h1 (Nat.le_refl _)
        (by omega)
      have hstep : insStep Y x0 x i = (shift Y x0 Y[x[x0 + i]!]! i x).1.set!
          (x0 + (shift Y x0 Y[x[x0 + i]!]! i x).2) x[x0 + i]! := rfl
      rw [hstep, e1, ht]
      have hpos := shift_le Y x0 Y[x[x0 + i]!]! i x
      refine insSort_rep hk x0 nn f (i + 1) _ _ (e2.set (by omega) _) (e3.set (by omega) (hb (x0 + i) (by omega)))
        (by omega) (by omega) (by simp; omega) |>.imp id (fun h => h.imp id (by simp [e4]))
    · rw [if_neg hi, show nn - i = 0 by omega]; simp only [List.range'_zero, List.foldl_nil]
      exact ⟨hl, hb, by simp⟩

theorem med3_eq (a b c : Nat) : med3 (a : Int) b c = (median a b c : Int) := by
  unfold med3 median
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : c ≤ a <;> by_cases h4 : a ≤ c <;>
    by_cases h5 : c ≤ b <;> simp [h1, h2, h3, h4, h5]

end NautyVerified.Sparse.RefineSg.SortRep
