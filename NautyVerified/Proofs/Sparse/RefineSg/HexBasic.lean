import NautyVerified.Proofs.Sparse.RefineSg.Model
import HexGraphIso.Nauty.Search.Refine

/-!
# Basic facts for the proof of `RefineSg.RunHex`

The model's `MASH` and `int` wrapping on the values the refinement produces, and pointwise
updates.
-/

namespace NautyVerified.Sparse.RefineSg

theorem mash_nat (l i : Nat) : mash l (i : Int) = Hex.GraphIso.Nauty.mash l i := by
  unfold mash Hex.GraphIso.Nauty.mash
  rw [show (0o77777 : Nat) = 2 ^ 15 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem mash_lt (l : Nat) (i : Int) : mash l i < 32768 := by
  unfold mash; omega

theorem i32_of {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : i32 x = x := by
  unfold i32; omega

@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by
  simp [upd]

theorem upd_ne {α : Type} (f : Nat → α) {i j : Nat} (x : α) (h : j ≠ i) : upd f i x j = f j := by
  simp [upd, h]

theorem upd_apply {α : Type} (f : Nat → α) (i : Nat) (x : α) (j : Nat) :
    upd f i x j = if j = i then x else f j := rfl

end NautyVerified.Sparse.RefineSg
