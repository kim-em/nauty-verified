import Track4.Fn.T3Refine.PureEC

/-!
# The CT3 model against the old one: the nontrivial walk

`nt_sim`: when the old `ntCells` succeeds from a state related to the new one, `ntCellsE`
succeeds with the same state but `count`, and the relation holds after.
-/

namespace Track3.Refine.PureE

theorem nt_sim (P : Par) (sp : Spl) :
    ∀ k cell1 prev (s r : St) (CE : Nat → Int), ntCells P sp k cell1 prev s = some r →
      s.ptn (P.n - 1) ≤ P.level → Agree P.level s.ptn s.count CE →
      EndInv P.n P.level s.ptn CE → Chain s.count s.ptn P.level P.n cell1 →
      StartF s.ptn P.level cell1 → StartF s.ptn P.level prev → prev ≤ cell1 →
      ∃ CE', ntCellsE P sp k cell1 prev { s with count := CE } = some { r with count := CE' } ∧
        Agree P.level r.ptn r.count CE' ∧ EndInv P.n P.level r.ptn CE'
  | 0, cell1, prev, s, r, CE, h, _, hA, hE, _, _, _, _ => by
    rw [ntCells] at h
    split at h
    · cases h
    · cases h
      refine ⟨CE, ?_, hA, hE⟩
      rw [ntCellsE, ite_eq_right (by assumption)]
  | k + 1, cell1, prev, s, r, CE, h, hl, hA, hE, hch, hs1, hsp, hpc => by
    rw [ntCells] at h
    by_cases hc1 : ¬ cell1 < P.n
    · rw [ite_eq_right hc1] at h
      cases h
      exact ⟨CE, by rw [ntCellsE, ite_eq_right hc1], hA, hE⟩
    replace hc1 : cell1 < P.n := by omega
    rw [ite_eq_left hc1] at h
    rw [ntCellsE, ite_eq_left hc1]
    have hnx : CE cell1 = s.count cell1 := hA cell1 hs1
    have hnx' : ({ s with count := CE } : St).count cell1 = s.count cell1 := hnx
    rw [hnx']
    obtain ⟨hlt, hsn, hch'⟩ : (cell1 : Int) < s.count cell1 ∧
        StartF s.ptn P.level (s.count cell1).toNat ∧
        Chain s.count s.ptn P.level P.n (s.count cell1).toNat := by
      cases hch with
      | fin h => omega
      | step _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
    rw [ite_eq_right (by omega)] at h ⊢
    generalize hnext : s.count cell1 = next at hlt hsn hch' h
    obtain ⟨e1, e2, e3, e4⟩ := ce_spec hl hc1
    have hbef := ce_before hl hc1 hsn (by omega)
    generalize hce : cellEnd s.ptn P.level (P.n - cell1) cell1 = cell2 at e1 e2 e3 e4 h hbef
    by_cases hsg : s.ptn cell1 ≤ P.level
    · -- a singleton cell
      have h12 : cell1 = cell2 := by
        refine Classical.byContradiction fun hne => ?_
        have := e4 cell1 (Nat.le_refl _) (by omega); omega
      rw [ite_eq_left h12] at h
      have hsg' : ({ s with count := CE } : St).ptn cell1 ≤ P.level := hsg
      rw [ite_eq_left hsg']
      by_cases h0 : cell1 = 0
      · rw [ite_eq_left h0] at h ⊢
        exact nt_sim P sp k _ prev s r CE h hl hA hE hch' hsn hsp (by omega)
      · rw [ite_eq_right h0] at h ⊢
        refine nt_sim P sp k _ prev { s with count := upd s.count prev next } r (upd CE prev next)
          h hl ?_ ?_ ?_ hsn hsp (by omega)
        · intro j hj
          show upd CE prev next j = upd s.count prev next j
          simp only [upd]; split
          · rfl
          · exact hA j hj
        · intro c hs hc hgt
          show upd CE prev next (c + 1) = _
          rw [upd_ne' _ _ _ (Ne.symm (start_ne hsp hgt))]
          exact hE c hs hc hgt
        · exact hch'.congr (fun j hj => upd_ne' _ _ _ (by omega)) (fun _ _ => rfl)
    · -- a nonsingleton cell: the end is loaded
      have hgt1 : P.level < s.ptn cell1 := by omega
      have h12 : cell1 ≠ cell2 := fun h => by rw [← h] at e3; omega
      rw [ite_eq_right h12] at h
      have hsg' : ¬ ({ s with count := CE } : St).ptn cell1 ≤ P.level := hsg
      rw [ite_eq_right hsg']
      have hend : endAt P ({ s with count := CE } : St).count cell1 = some cell2 := by
        rw [← hce]; exact endAt_eq hE hl hs1 hc1 hgt1
      rw [hend]
      dsimp only
      generalize hN : ntCell P sp cell1 cell2 s = N at h
      rcases N with _ | ⟨s', b⟩
      · cases h
      dsimp only at h
      obtain ⟨hNE, hcf, hpf, hunsplit⟩ := ntCell_E P sp (by omega) hN CE
      rw [hNE]
      generalize hOV : (fun j => if cell1 ≤ j ∧ j < cell1 + (cell2 + 1 - cell1) then s'.count j
        else CE j) = OV
      have hOVin : ∀ j, cell1 ≤ j → j ≤ cell2 → OV j = s'.count j := fun j h1 h2 => by
        rw [← hOV]; exact ite_eq_left ⟨h1, by omega⟩
      have hOVout : ∀ j, (j < cell1 ∨ cell2 < j) → OV j = CE j := fun j hj => by
        rw [← hOV]; exact ite_eq_right (by omega)
      have hcf' : ∀ j, (j < cell1 ∨ cell2 < j) → s'.count j = s.count j :=
        fun j hj => hcf j (by omega)
      -- the new partition
      have hsT1 : StartF s'.ptn P.level cell1 :=
        start_frame hs1 fun h0 => hpf _ (by omega)
      have hsTn : StartF s'.ptn P.level next.toNat :=
        start_frame hsn fun h0 => hpf _ (by omega)
      have hl' : s'.ptn (P.n - 1) ≤ P.level := by rw [hpf _ (by omega)]; exact hl
      have hstop : s'.ptn cell2 ≤ P.level := by rw [hpf _ (by omega)]; exact e3
      -- Agree on the starts of `s'.ptn`, with `count[cell1] = next`
      have hA2 : Agree P.level s'.ptn (upd s'.count cell1 next) (upd OV cell1 next) := by
        intro j hj
        by_cases hj1 : j = cell1
        · subst hj1; rw [upd_self', upd_self']
        rw [upd_ne' _ _ _ hj1, upd_ne' _ _ _ hj1]
        by_cases hin : cell1 ≤ j ∧ j ≤ cell2
        · exact hOVin j hin.1 hin.2
        · have hj0 : StartF s.ptn P.level j :=
            start_frame hj fun h0 => (hpf _ (by omega)).symm
          rw [hOVout j (by omega), hcf' j (by omega)]
          exact hA j hj0
      cases b with
      | false =>
        dsimp only
        have hp : s'.ptn = s.ptn := hunsplit rfl
        have hrl : relink P s'.ptn cell1 cell2 next (cell2 + 1 - cell1) cell1 cell1
            (upd s'.count cell1 next) = (upd s'.count cell1 next, cell1) := by
          rw [hp]; exact relink_unsplit' P s.ptn next _ e1 hce
        rw [hrl] at h
        dsimp only at h
        refine nt_sim P sp k _ cell1 { s' with count := upd s'.count cell1 next } r
          (upd (upd OV cell1 next) (cell1 + 1) cell2) h hl' ?_ ?_ ?_ hsTn hsT1 (by omega)
        · intro j hj
          show upd (upd OV cell1 next) (cell1 + 1) cell2 j = upd s'.count cell1 next j
          rw [upd_ne' _ _ _ (start_ne hj (by rw [hp]; exact hgt1))]
          exact hA2 j hj
        · show EndInv P.n P.level s'.ptn (upd (upd OV cell1 next) (cell1 + 1) cell2)
          rw [hp]
          refine endInv_local (a := cell1) (b := cell2) hE hl hs1 e1 (fun _ _ => rfl) ?_ ?_
          · intro c hc hs hgt
            have hc1' : c + 1 ≠ cell1 := by
              rcases hc with hc | hc
              · exact fun h => start_ne hs1 hgt h.symm
              · omega
            rw [upd_ne' _ _ _ (by omega), upd_ne' _ _ _ hc1', hOVout _ (by omega)]
          · intro c hc1c hc2c hs hcn hgt
            have : c = cell1 := Classical.byContradiction fun hne => by
              rcases hs with h | h
              · omega
              · have := e4 (c - 1) (by omega) (by omega); omega
            subst this
            rw [upd_self', hce]
        · refine hch'.congr (fun j hj => ?_) (fun j hj => by rw [hp])
          show upd s'.count cell1 next j = s.count j
          rw [upd_ne' _ _ _ (by omega), hcf' j (by omega)]
      | true =>
        dsimp only at h ⊢
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := relinkE_sim P s'.ptn cell1 cell2 next hl' e2 hstop
          (cell2 + 1 - cell1) cell1 cell1 (upd s'.count cell1 next) (upd OV cell1 next)
          (by omega) hsT1 hsT1 (by omega) hA2 (fun c h1 h2 => absurd h2 (by omega))
        rw [r1]
        refine nt_sim P sp k _ _ { s' with count := (relink P s'.ptn cell1 cell2 next
          (cell2 + 1 - cell1) cell1 cell1 (upd s'.count cell1 next)).1 } r _ h hl' r4 ?_ ?_ hsTn r2
          (by omega)
        · refine endInv_local (a := cell1) (b := cell2) hE hl hs1 e1
            (fun j hj => hpf j (by omega)) ?_ (fun c h1 h2 hs hcn hgt => r5 c h1 h2 hs hcn hgt)
          intro c hc hs hgt
          have hc1' : c + 1 ≠ cell1 := by
            rcases hc with hc | hc
            · exact fun h => start_ne hsT1 hgt h.symm
            · omega
          rw [r6 (c + 1) (fun h => start_ne h hgt rfl) (by omega), upd_ne' _ _ _ hc1',
            hOVout _ (by omega)]
        · refine hch'.congr (fun j hj => ?_) (fun j hj => hpf j (by omega))
          show (relink P s'.ptn cell1 cell2 next (cell2 + 1 - cell1) cell1 cell1
            (upd s'.count cell1 next)).1 j = s.count j
          rw [r7 j (by omega), upd_ne' _ _ _ (by omega), hcf' j (by omega)]

end Track3.Refine.PureE
