import NautyVerified.Proofs.RefineCore.Cut
import NautyVerified.Proofs.RefineCore.Corr
import NautyVerified.Proofs.RefineCells.Hex

/-!
# Cut contents and the splitter choice against HexGraphIso

`wrap32_of`: an `int`-ranged value survives the cut. `setRep_cutW`: the cut words still
represent the set. `pick_eq`: the model's splitter choice (`hint`, then `nextelement` after
`hint`, then from `-1`) is HexGraphIso's `pickSplit`.
-/

namespace NautyVerified.RefineCore

open NautyVerified.Spec Hex.GraphIso.Nauty
open NautyVerified.RefineCells (le intAt intBytes leBytes isElt isElt_eq)

theorem le_leBytes : ∀ (k v : Nat), v < 256 ^ k → le (leBytes k v) = v :=
  wordAt_words.le_leBytes'

theorem wrap32_of {v : Int} (h0 : 0 ≤ v) (h : v < 2 ^ 31) : wrap32 v = v := by
  simp only [wrap32, intAt, intBytes, Nat.mul_zero, List.drop_zero]
  have hm : v % 2 ^ 32 = v := Int.emod_eq_of_lt h0 (by omega)
  rw [hm, List.take_of_length_le (by rw [length_leBytes]; exact Nat.le_refl _),
    le_leBytes 4 _ (by omega)]
  rw [if_pos (by omega)]; omega

theorem setRep_cutW {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) :
    SetRep (cutW M a) M s := by
  refine ⟨h.1, fun v hv => ?_⟩
  rw [← h.2 v hv]
  simp only [SetwordsMem, cutW, if_pos (show v / 64 < M by omega)]

/-! ## `nextelement` -/

theorem nextElt_spec {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) :
    ∀ k v, 64 * M ≤ v + k →
      (∀ w, nextElt a M k v = some w →
        s.mem w = true ∧ v ≤ w ∧ ∀ u, v ≤ u → u < w → s.mem u = false) ∧
      (nextElt a M k v = none → ∀ u, v ≤ u → s.mem u = false)
  | 0, v, hk => by
    refine ⟨fun w hw => by simp [nextElt] at hw, fun _ u hu => ?_⟩
    rcases hm : s.mem u with _ | _
    · rfl
    · have := VSet.mem_lt hm; have := h.1; omega
  | k + 1, v, hk => by
    have hout : ∀ u, 64 * M ≤ u → s.mem u = false := fun u hu => by
      rcases hm : s.mem u with _ | _
      · rfl
      · have := VSet.mem_lt hm; have := h.1; omega
    simp only [nextElt]
    by_cases hv : v < 64 * M
    · rw [if_pos hv]
      by_cases hz : v % 64 = 0 ∧ a (v / 64) = 0
      · rw [if_pos hz]
        have hz' : ∀ u, v ≤ u → u < v + 64 → s.mem u = false := fun u h1 h2 => by
          rw [← h.2 u (by omega)]
          simp only [SetwordsMem]
          rw [show u / 64 = v / 64 by omega, hz.2]; simp
        have ih := nextElt_spec h k (v + 64) (by omega)
        refine ⟨fun w hw => ?_, fun hn u hu => ?_⟩
        · obtain ⟨h1, h2, h3⟩ := ih.1 w hw
          refine ⟨h1, by omega, fun u hu1 hu2 => ?_⟩
          by_cases hu : u < v + 64
          · exact hz' u hu1 hu
          · exact h3 u (by omega) hu2
        · by_cases hu' : u < v + 64
          · exact hz' u hu hu'
          · exact ih.2 hn u (by omega)
      · rw [if_neg hz]
        have hmv : isElt a v = s.mem v := isElt_eq h hv
        by_cases he : isElt a v
        · rw [if_pos he]
          refine ⟨fun w hw => ?_, fun hn => by cases hn⟩
          cases hw
          exact ⟨by rw [← hmv]; exact he, Nat.le_refl _, fun u h1 h2 => absurd h2 (by omega)⟩
        · rw [if_neg he]
          have hv' : s.mem v = false := by rw [← hmv]; simpa using he
          have ih := nextElt_spec h k (v + 1) (by omega)
          refine ⟨fun w hw => ?_, fun hn u hu => ?_⟩
          · obtain ⟨h1, h2, h3⟩ := ih.1 w hw
            refine ⟨h1, by omega, fun u hu1 hu2 => ?_⟩
            by_cases huv : u = v
            · subst huv; exact hv'
            · exact h3 u (by omega) hu2
          · by_cases huv : u = v
            · subst huv; exact hv'
            · exact ih.2 hn u (by omega)
    · rw [if_neg hv]
      exact ⟨fun w hw => (by cases hw), fun _ u hu => hout u (by omega)⟩

theorem nextElt_eq {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s)
    (q : Option Nat) (_hq : VSet.scanStart q ≤ 64 * M) :
    nextElt a M (64 * M + 1) (VSet.scanStart q) = s.nextElem q := by
  have hs := nextElt_spec h (64 * M + 1) (VSet.scanStart q) (by omega)
  rcases hr : nextElt a M (64 * M + 1) (VSet.scanStart q) with _ | w
  · exact (VSet.nextElem_eq_none_iff.2 (hs.2 hr)).symm
  · exact (VSet.nextElem_eq_some_iff.2 (hs.1 w hr)).symm

theorem pick_eq {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) {hint : Nat}
    (hh : hint < n) : pick M a hint = pickSplit s hint := by
  have h1 := h.1
  simp only [pick, pickSplit, isElt_eq h (show hint < 64 * M by omega)]
  split
  · rfl
  · rw [show hint + 1 = VSet.scanStart (some hint) from rfl, nextElt_eq h _ (by
      simp only [VSet.scanStart]; omega),
      show (0 : Nat) = VSet.scanStart none from rfl, nextElt_eq h _ (by simp [VSet.scanStart])]
    rfl

end NautyVerified.RefineCore
