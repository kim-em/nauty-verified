import Track4.Fn.T3Refine.Model
import Track4.Fn.T3Refine.PureCellsHexList

/-!
# The model's list walks against track 2's

`cellEnd` and `relink` of `Model.lean` are track 2's (`PureCellsModel.lean`), and the initial list
`build` is `relink` over the whole of `[0, n)` (the cell `[0, n - 1]` with `next = n`), so it
leaves a valid list (`build_ok`, by track 2's `relink_sim` and `CellList.SpliceInv.built`).
-/

namespace Track3.Refine

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine

/-- Track 2's parameters for the model's `Par`, with the splitter window `wlo`, `wn`, `ws`. -/
def toC (P : Par) (wlo wn : Nat) (ws : Nat → BitVec 64) : Cells.Par :=
  { n := P.n, m := P.m, wlo, wn, level := P.level, g := P.g, ws }

theorem upd_eq : @upd = @Cells.upd := rfl

theorem cellEnd_eq : cellEnd = Cells.cellEnd := by
  funext f L k
  induction k with
  | zero => funext j; rfl
  | succ k ih => funext j; simp only [cellEnd, Cells.cellEnd, ih]

theorem relink_eq (P : Par) (wlo wn : Nat) (ws : Nat → BitVec 64) (f : Nat → Int)
    (c e : Nat) (next : Int) :
    ∀ k p prev count, relink P f c e next k p prev count =
      Cells.relink (toC P wlo wn ws) f c e next k p prev count
  | 0, _, _, _ => rfl
  | k + 1, p, prev, count => by
    simp only [relink, Cells.relink, ← cellEnd_eq, ← upd_eq, toC]
    by_cases h1 : p ≤ e
    · simp only [h1, ↓reduceIte]
      by_cases h2 : p ≠ cellEnd f P.level (P.n - p) p ∧ p ≠ c
      · rw [ite_eq_left h2, ite_eq_left h2]; exact relink_eq P wlo wn ws f c e next k _ _ _
      · rw [ite_eq_right h2, ite_eq_right h2]; exact relink_eq P wlo wn ws f c e next k _ _ _
    · simp only [h1, ↓reduceIte]

theorem build_eq (P : Par) (hn : 0 < P.n) (f : Nat → Int) :
    ∀ k p prev count, build P f k p prev count =
      (relink P f 0 (P.n - 1) P.n k p prev count).1
  | 0, _, _, _ => rfl
  | k + 1, p, prev, count => by
    simp only [build, relink]
    by_cases h1 : p < P.n
    · have h1' : p ≤ P.n - 1 := by omega
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : p ≠ cellEnd f P.level (P.n - p) p ∧ p ≠ 0
      · rw [ite_eq_left h2, ite_eq_left h2]; exact build_eq P hn f k _ _ _
      · rw [ite_eq_right h2, ite_eq_right h2]; exact build_eq P hn f k _ _ _
    · have h1' : ¬ p ≤ P.n - 1 := by omega
      simp only [h1, h1', ↓reduceIte]

/-- **The initial list is valid**: from `ptn` holding the partition `A` (closed at `n - 1`),
`build` leaves in `count` the list of the cells of `A`. -/
theorem build_ok (P : Par) (hn : 0 < P.n) {level : Nat} (hL : P.level = level) {A : Array Nat}
    {f : Nat → Int} (hf : ∀ i, i ≤ P.n - 1 → f i = (A[i]! : Int)) (hlast : A[P.n - 1]! ≤ level)
    (count : Nat → Int) :
    CellList.ListOk (Cells.cvOf (build P f P.n 0 0 (upd count 0 P.n))) A level P.n := by
  rw [build_eq P hn, relink_eq P 0 0 (fun _ => 0)]
  have h0 : CellList.SpliceInv (Cells.cvOf (upd count 0 (P.n : Int))) A level 0 P.n 0 0 := by
    rw [upd_eq, Cells.cvOf_upd]
    exact CellList.SpliceInv.init _ A level 0 P.n
  have h := (Cells.relink_sim (P := toC P 0 0 (fun _ => 0)) (c := 0) (e := P.n - 1) (nx := P.n)
    (next := (P.n : Int)) hL hf hlast (by simp [toC]; omega) (by simp)
    P.n 0 0 _ (Nat.le_refl _) (by omega) (by omega) h0).1
  rw [show P.n - 1 + 1 = P.n by omega] at h
  exact CellList.SpliceInv.built hn h

end Track3.Refine
