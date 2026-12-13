import Track4.Fn.T3Refine.PureTrivB
import Track4.Fn.T3Refine.PureNtPass

/-!
# The splitter choice and the two passes of one main-loop step

`pick_eq`: the model's `pick` (hint, then `nextFrom` after it, then from `0`) is HexGraphIso's
`pickSplit` on the represented active set. `pass_triv`: the trivial pass is `refineTrivial`.
-/

namespace Track3.Refine.Pure

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine

theorem nextElem_skip {n : Nat} {W : VSet n} {pos : Option Nat} {j : Nat}
    (hj : VSet.scanStart pos = j) (hm : W.mem j = false) : W.nextElem pos = W.nextElem (some j) := by
  rcases h : W.nextElem (some j) with _ | v
  · rw [VSet.nextElem_eq_none_iff] at h ⊢
    intro w hw
    by_cases hwj : w = j
    · subst hwj; exact hm
    · rw [hj] at hw; exact h w (by simp only [VSet.scanStart]; omega)
  · rw [VSet.nextElem_eq_some_iff] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    simp only [VSet.scanStart] at h2 h3
    refine ⟨h1, by rw [hj]; omega, fun w hw1 hw2 => ?_⟩
    rw [hj] at hw1
    by_cases hwj : w = j
    · subst hwj; exact hm
    · exact h3 w (by omega) hw2

theorem nextFrom_eq {n M : Nat} {a : Nat → BitVec 64} {W : VSet n} (h : SetRep a M W) :
    ∀ k j (pos : Option Nat), VSet.scanStart pos = j → 64 * M ≤ j + k →
      nextFrom a M k j = W.nextElem pos
  | 0, j, pos, hj, hk => by
    rw [nextFrom]
    symm
    rw [VSet.nextElem_eq_none_iff]
    intro w hw
    rcases hm : W.mem w with _ | _
    · rfl
    · have := VSet.mem_lt hm; have := h.1; omega
  | k + 1, j, pos, hj, hk => by
    rw [nextFrom]
    by_cases hjm : j < 64 * M
    · rw [ite_eq_left hjm, isElt_eq', Cells.isElt_eq h hjm]
      rcases hm : W.mem j with _ | _
      · rw [ite_eq_right (by simp), nextElem_skip hj hm]
        exact nextFrom_eq h k (j + 1) (some j) rfl (by omega)
      · rw [ite_eq_left rfl]
        symm
        rw [VSet.nextElem_eq_some_iff]
        exact ⟨hm, by rw [hj]; exact Nat.le_refl _, fun w h1 h2 => by rw [hj] at h1; omega⟩
    · rw [ite_eq_right hjm]
      symm
      rw [VSet.nextElem_eq_none_iff]
      intro w hw
      rcases hm : W.mem w with _ | _
      · rfl
      · have := VSet.mem_lt hm; have := h.1; omega

theorem pick_eq {n M : Nat} {a : Nat → BitVec 64} {W : VSet n} (h : SetRep a M W) {hint : Nat}
    (hh : hint < n) : pick M a hint = pickSplit W hint := by
  have hn := h.1
  rw [pick, pickSplit, isElt_eq', Cells.isElt_eq h (by omega)]
  split
  · rfl
  · rw [nextFrom_eq h (64 * M) (hint + 1) (some hint) rfl (by omega),
      nextFrom_eq h (64 * M) 0 none rfl (by omega)]
    cases W.nextElem (some hint) <;> rfl

end Track3.Refine.Pure
