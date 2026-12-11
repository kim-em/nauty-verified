import HexGraphIso.Nauty.Search.Refine

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

/-- The unprocessed region strictly shrinks on both edges of the split loop. -/
def remaining (left right : Int) : Nat := (right + 1 - left).toNat

/-- Any sufficient fuel gives the exact same sequence of swaps and final
pointers as running the unfuelled machine loop to completion. -/
theorem splitCellLoop_fuel {g : VSet n} (lab : Array Nat) (left right : Int)
    (fuel fuel' : Nat) (h : remaining left right ≤ fuel)
    (h' : remaining left right ≤ fuel') :
    splitCellLoop g fuel lab left right = splitCellLoop g fuel' lab left right := by
  induction fuel generalizing fuel' lab left right with
  | zero =>
    have crossed : ¬ left ≤ right := by simp only [remaining] at h; omega
    cases fuel' <;> simp [splitCellLoop, crossed]
  | succ fuel ih =>
    cases fuel' with
    | zero =>
      have crossed : ¬ left ≤ right := by simp only [remaining] at h'; omega
      simp [splitCellLoop, crossed]
    | succ fuel' =>
      simp only [splitCellLoop]
      by_cases live : left ≤ right
      · simp only [live, ite_true]
        split <;> apply ih <;> simp only [remaining] at h h' ⊢ <;> omega
      · simp [live]

end NautyVerified.Standalone
