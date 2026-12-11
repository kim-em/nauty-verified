import Init.Data.List.Sort.Lemmas
import Lean.Elab.Tactic.Omega

namespace NautyVerified.Build.AssignColors

-- The spill-slot search sorts by offset. Structural fuel makes both recursive
-- calls visible to the kernel when a node has several stack conflicts.
private def mergeFuel {α : Type u} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | fuel+1, a :: xs, b :: ys =>
    if le a b then a :: mergeFuel le fuel xs (b :: ys) else b :: mergeFuel le fuel (a :: xs) ys

private theorem mergeFuel_eq {α : Type u} (le : α → α → Bool) (fuel : Nat) (xs ys : List α)
    (h : xs.length + ys.length ≤ fuel) : mergeFuel le fuel xs ys = xs.merge ys le := by
  induction fuel generalizing xs ys with
  | zero => simp at h; obtain ⟨rfl, rfl⟩ := h; simp [mergeFuel]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons a xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons b ys =>
        rw [List.merge, mergeFuel]
        split <;> congr 1 <;> apply ih <;> simp at * <;> omega

private def checkedMerge {α : Type u} (xs ys : List α) (le : α → α → Bool) :=
  mergeFuel le (xs.length + ys.length) xs ys

private theorem merge_eq : @List.merge.{u} = @checkedMerge := by
  funext α xs ys le
  exact (mergeFuel_eq le _ xs ys (Nat.le_refl _)).symm

private def sortFuel {α : Type u} (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [a] => [a]
  | fuel+1, a :: b :: xs =>
    let all := a :: b :: xs
    let parts := all.splitAt ((all.length + 1) / 2)
    checkedMerge (sortFuel le fuel parts.1) (sortFuel le fuel parts.2) le

private theorem sortFuel_eq {α : Type u} (le : α → α → Bool) (fuel : Nat) (xs : List α)
    (h : xs.length ≤ fuel) : sortFuel le fuel xs = xs.mergeSort le := by
  induction fuel generalizing xs with
  | zero => cases xs <;> simp_all [sortFuel]
  | succ n ih =>
    cases xs with
    | nil => simp [sortFuel]
    | cons a xs =>
      cases xs with
      | nil => simp [sortFuel]
      | cons b xs =>
        rw [List.mergeSort.eq_3, sortFuel]
        simp only [List.MergeSort.Internal.splitInTwo]
        rw [← merge_eq, ih, ih] <;> simp [List.splitAt_eq] <;> simp at h <;> omega

private def checkedSort {α : Type u} (xs : List α) (le : α → α → Bool) := sortFuel le xs.length xs

theorem sort_eq : @List.mergeSort.{u} = @checkedSort := by
  funext α xs le
  exact (sortFuel_eq le xs.length xs (Nat.le_refl _)).symm

end NautyVerified.Build.AssignColors
