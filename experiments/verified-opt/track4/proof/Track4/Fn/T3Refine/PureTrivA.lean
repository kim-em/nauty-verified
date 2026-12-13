import Track4.Fn.T3Refine.PureNtB

/-!
# The trivial pass's swap loop and bookkeeping against HexGraphIso

`split_sim`: the model's swap loop `split` is HexGraphIso's `splitCellLoop` (each step moves one
pointer, so both stop with `c1 = c2 + 1` within their fuel). `trivSplit_sim`: `trivSplit` is
`trivialSplit` plus the list update.
-/

namespace Track3.Refine.Pure

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine

theorem split_sim {n : Nat} {P : Par} {v : Nat} {gRow : VSet n}
    (hadj : ∀ x < n, adj P v x = gRow.mem x) :
    ∀ (fuel F : Nat) (lab : Nat → Int) (A : Array Nat) (c1 c2 : Int),
      0 ≤ c1 → c2 < (n : Int) → c1 ≤ c2 + 1 → (c2 + 1 - c1).toNat ≤ fuel →
      (c2 + 1 - c1).toNat < F → A.size = n → LabOk A n → (∀ i < n, lab i = (A[i]! : Int)) →
      ∃ lab', split P v fuel lab c1 c2 =
          some (lab', (splitCellLoop gRow F A c1 c2).2.1, (splitCellLoop gRow F A c1 c2).2.2) ∧
        ∀ i < n, lab' i = ((splitCellLoop gRow F A c1 c2).1[i]! : Int)
  | fuel, 0, _, _, _, _, _, _, _, _, hF, _, _, _ => absurd hF (Nat.not_lt_zero _)
  | 0, F + 1, lab, A, c1, c2, h0, h2, h12, hf, hF, hA, hok, hl => by
    have hlt : c2 < c1 := by omega
    rw [split, ite_eq_right (by omega), splitCellLoop, ite_eq_right (by omega)]
    exact ⟨lab, rfl, hl⟩
  | fuel + 1, F + 1, lab, A, c1, c2, h0, h2, h12, hf, hF, hA, hok, hl => by
    rw [split, splitCellLoop]
    by_cases hle : c1 ≤ c2
    · rw [ite_eq_left hle, ite_eq_left hle]
      dsimp only
      have hc1 : c1.toNat < n := by omega
      have hc2 : c2.toNat < n := by omega
      have hA1 : lab c1.toNat = (A[c1.toNat]! : Int) := hl _ hc1
      have hA2 : lab c2.toNat = (A[c2.toNat]! : Int) := hl _ hc2
      have hb1 : A[c1.toNat]! < n := hok _ (by omega)
      have hb2 : A[c2.toNat]! < n := hok _ (by omega)
      rw [hA1, Int.toNat_natCast, hadj _ hb1]
      by_cases hm : gRow.mem A[c1.toNat]! = true
      · rw [ite_eq_left hm, ite_eq_left hm]
        exact split_sim hadj fuel F lab A (c1 + 1) c2 (by omega) h2 (by omega) (by omega) (by omega)
          hA hok hl
      · rw [ite_eq_right hm, ite_eq_right hm]
        refine split_sim hadj fuel F _ _ c1 (c2 - 1) h0 (by omega) (by omega) (by omega) (by omega)
          (by rw [Array.size_set!, Array.size_set!]; exact hA)
          (labOk_set! (labOk_set! hok hb2 _) hb1 _) fun i hi => ?_
        simp only [upd]
        by_cases hi2 : i = c2.toNat
        · subst hi2
          rw [ite_eq_left rfl, Array.getElem!_set!_self _ _ _ (by rw [Array.size_set!]; omega)]
        · rw [ite_eq_right hi2, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi2)]
          by_cases hi1 : i = c1.toNat
          · subst hi1
            rw [ite_eq_left rfl, Array.getElem!_set!_self _ _ _ (by omega), hA2]
          · rw [ite_eq_right hi1, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi1)]
            exact hl i hi
    · rw [ite_eq_right hle, ite_eq_right hle]
      exact ⟨lab, rfl, hl⟩

theorem trivSplit_no (P : Par) {n : Nat} (level c e : Nat) (next c1 c2 : Int) (s : St)
    (st : RefineSt n) (h : ¬ (c2 ≥ (c : Int) ∧ c1 ≤ (e : Int))) :
    trivSplit P c e next c1 c2 s = (s, c) ∧ trivialSplit level c e c1 c2 st = st := by
  rw [trivSplit, ite_eq_right h]
  refine ⟨rfl, ?_⟩
  unfold trivialSplit
  split
  · next h' => exact absurd h' h
  · rfl

theorem trivSplit_yes {n : Nat} {P : Par} {level : Nat} (hl : P.level = level) {s : St}
    {st : RefineSt n} (hr : R P.m s st) (hps : st.ptn.size = n) {c e : Nat} (next c1 c2 : Int)
    (he : e < n) (h12 : c1 = c2 + 1) (h1 : c2 ≥ (c : Int)) (h2 : c1 ≤ (e : Int)) :
    (trivSplit P c e next c1 c2 s).2 = c1.toNat ∧
      (trivSplit P c e next c1 c2 s).1.count = upd (upd s.count c1.toNat next) c c1 ∧
      R P.m (trivSplit P c e next c1 c2 s).1 (trivialSplit level c e c1 c2 st) ∧
      (trivialSplit level c e c1 c2 st).ptn = st.ptn.set! c2.toNat level ∧
      (trivialSplit level c e c1 c2 st).maxpos = st.maxpos ∧
      (st.hint < n → (trivialSplit level c e c1 c2 st).hint < n) := by
  have hc1 : c1.toNat < n := by omega
  have hc2 : c2.toNat < n := by omega
  have hcn : c < n := by omega
  have hptn : ∀ i < n, upd s.ptn c2.toNat P.level i = (((st.ptn.set! c2.toNat level)[i]! : Nat) : Int) := by
    intro i hi
    simp only [upd]
    by_cases hi2 : i = c2.toNat
    · subst hi2; rw [ite_eq_left rfl, Array.getElem!_set!_self _ _ _ (by omega), hl]
    · rw [ite_eq_right hi2, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi2)]; exact hr.ptn i hi
  have hmem : isElt s.active c = st.active.mem c :=
    Cells.isElt_eq hr.active (by have := hr.active.1; omega)
  have e1 : ((c1.toNat : Nat) : Int) = c1 := Int.toNat_of_nonneg (by omega)
  have e2 : ((c2.toNat : Nat) : Int) = c2 := Int.toNat_of_nonneg (by omega)
  have hcmp : (c2 - c ≥ e - c1) ↔ (c2.toNat - c ≥ e - c1.toNat) := by omega
  have hnc : s.numcells + 1 = ((st.numcells + 1 : Nat) : Int) := by
    have := hr.numcells; simp only [prj] at this; omega
  have hlc : mash s.longcode c2.toNat = Hex.GraphIso.Nauty.mash st.longcode c2.toNat := by
    have := hr.longcode; simp only [prj] at this; rw [this]; rfl
  rw [trivSplit, ite_eq_left ⟨h1, h2⟩]
  unfold trivialSplit
  rw [ite_eq_left ⟨h1, h2⟩]
  dsimp only
  by_cases hA : st.active.mem c = true ∨ c2.toNat - c ≥ e - c1.toNat
  · have hA' : isElt s.active c = true ∨ c2 - c ≥ e - c1 := by rw [hmem, hcmp]; exact hA
    rw [ite_eq_left hA', ite_eq_left hA]
    have hact : SetRep (addElt s.active c1.toNat) P.m (st.active.insert c1.toNat) :=
      Cells.setRep_addElt hr.active hc1
    by_cases hce : c1.toNat = e
    · rw [ite_eq_left (by omega : c1 = (e : Int))]
      rw [ite_eq_left (show (c1.toNat == e) = true by simp [hce])]
      exact ⟨rfl, rfl, ⟨hr.lab, hptn, hact, hnc,
        by simp only [prj]; omega, hr.maxpos, hlc⟩,
        rfl, rfl, fun _ => hc1⟩
    · rw [ite_eq_right (by omega : ¬ c1 = (e : Int))]
      rw [ite_eq_right (show ¬ (c1.toNat == e) = true by simp [hce])]
      exact ⟨rfl, rfl, ⟨hr.lab, hptn, hact, hnc,
        hr.hint, hr.maxpos, hlc⟩, rfl, rfl, id⟩
  · have hA' : ¬ (isElt s.active c = true ∨ c2 - c ≥ e - c1) := by rw [hmem, hcmp]; exact hA
    rw [ite_eq_right hA', ite_eq_right hA]
    have hact : SetRep (addElt s.active c) P.m (st.active.insert c) :=
      Cells.setRep_addElt hr.active hcn
    by_cases hce : c2.toNat = c
    · rw [ite_eq_left (by omega : c2 = (c : Int))]
      rw [ite_eq_left (show (c2.toNat == c) = true by simp [hce])]
      exact ⟨rfl, rfl, ⟨hr.lab, hptn, hact, hnc,
        rfl, hr.maxpos, hlc⟩,
        rfl, rfl, fun _ => hcn⟩
    · rw [ite_eq_right (by omega : ¬ c2 = (c : Int))]
      rw [ite_eq_right (show ¬ (c2.toNat == c) = true by simp [hce])]
      exact ⟨rfl, rfl, ⟨hr.lab, hptn, hact, hnc,
        hr.hint, hr.maxpos, hlc⟩, rfl, rfl, id⟩

end Track3.Refine.Pure
