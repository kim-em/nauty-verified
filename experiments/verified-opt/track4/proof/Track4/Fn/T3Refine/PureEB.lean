import Track4.Fn.T3Refine.PureEA

/-!
# The CT3 model against the old one: the trivial pass

`Chain`: the old walk's path from `cell1` (every listed start is a cell start, the links move
forward), which the old proof's valid list gives at a pass's start. `triv_sim`: when the old
`trivCells` succeeds from a state related to the new one, `trivCellsE` succeeds with the same
state but `count`, and the relation holds after.
-/

namespace Track3.Refine.PureE

theorem upd_self' {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by
  simp [upd]

theorem upd_ne' {α : Type} (f : Nat → α) (i : Nat) (v : α) {j : Nat} (h : j ≠ i) :
    upd f i v j = f j := by
  simp [upd, h]

/-- The old walk's path from `c`: each listed start `< n` links forward to a cell start. -/
inductive Chain (C ptn : Nat → Int) (L : Int) (n : Nat) : Nat → Prop
  | fin {c : Nat} : n ≤ c → Chain C ptn L n c
  | step {c : Nat} : c < n → (c : Int) < C c → StartF ptn L (C c).toNat →
      Chain C ptn L n (C c).toNat → Chain C ptn L n c

theorem Chain.congr {C C' ptn ptn' : Nat → Int} {L : Int} {n c : Nat} (h : Chain C ptn L n c)
    (hC : ∀ j, c ≤ j → C' j = C j) (hp : ∀ j, c ≤ j → ptn' j = ptn j) : Chain C' ptn' L n c := by
  induction h with
  | fin h => exact .fin h
  | @step c hc hlt hs _ ih =>
    have e := hC c (Nat.le_refl _)
    refine .step hc (by rw [e]; exact hlt) ?_ ?_
    · rw [e]
      rcases hs with h | h
      · exact .inl h
      · right; rw [hp _ (by omega)]; exact h
    · rw [e]
      exact ih (fun j hj => hC j (by omega)) (fun j hj => hp j (by omega))

theorem start_frame {ptn ptn' : Nat → Int} {L : Int} {j : Nat} (h : StartF ptn L j)
    (hf : j ≠ 0 → ptn' (j - 1) = ptn (j - 1)) : StartF ptn' L j := by
  by_cases h0 : j = 0
  · exact .inl h0
  · rcases h with h | h
    · exact .inl h
    · right; rw [hf h0]; exact h

/-! ## The swap loop -/

theorem split_ends (P : Par) (v : Nat) :
    ∀ k (lab : Nat → Int) (c1 c2 : Int), c1 ≤ c2 + 1 → ∀ lab' d1 d2,
      split P v k lab c1 c2 = some (lab', d1, d2) → d1 = d2 + 1 ∧ c1 ≤ d1 ∧ d2 ≤ c2
  | 0, lab, c1, c2, h12, lab', d1, d2, h => by
    rw [split] at h
    split at h
    · cases h
    · cases h; omega
  | k + 1, lab, c1, c2, h12, lab', d1, d2, h => by
    rw [split] at h
    split at h
    · dsimp only at h
      split at h
      · have := split_ends P v k _ _ _ (by omega) _ _ _ h; omega
      · have := split_ends P v k _ _ _ (by omega) _ _ _ h; omega
    · cases h; omega

theorem trivSplit_yes' (P : Par) (cell1 cell2 : Nat) (next c1 c2 : Int) (s : St)
    (h : c2 ≥ cell1 ∧ c1 ≤ cell2) :
    (trivSplit P cell1 cell2 next c1 c2 s).1.ptn = upd s.ptn c2.toNat P.level ∧
      (trivSplit P cell1 cell2 next c1 c2 s).1.count = upd (upd s.count c1.toNat next) cell1 c1 ∧
      (trivSplit P cell1 cell2 next c1 c2 s).2 = c1.toNat := by
  unfold trivSplit
  rw [ite_eq_left h]
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem trivSplit_no' (P : Par) (cell1 cell2 : Nat) (next c1 c2 : Int) (s : St)
    (h : ¬ (c2 ≥ cell1 ∧ c1 ≤ cell2)) :
    trivSplit P cell1 cell2 next c1 c2 s = (s, cell1) := by
  unfold trivSplit
  rw [ite_eq_right h]

theorem trivSplitE_eq (P : Par) (cell1 cell2 : Nat) (next c1 c2 : Int) (s : St)
    (CE : Nat → Int) :
    trivSplitE P cell1 cell2 next c1 c2 { s with count := CE } =
      if c2 ≥ cell1 ∧ c1 ≤ cell2 then
        ({ (trivSplit P cell1 cell2 next c1 c2 s).1 with
            count := upd (upd (if c1 ≠ cell2 then
                upd (if c2 ≠ cell1 then upd CE (cell1 + 1) c2 else CE) (c1.toNat + 1) cell2
              else (if c2 ≠ cell1 then upd CE (cell1 + 1) c2 else CE)) c1.toNat next) cell1 c1 },
          c1.toNat)
      else ({ s with count := CE }, cell1) := by
  unfold trivSplitE trivSplit
  dsimp only
  repeat' split
  all_goals rfl

/-! ## The trivial walk -/

theorem triv_sim (P : Par) (v : Nat) :
    ∀ k cell1 prev (s r : St) (CE : Nat → Int), trivCells P v k cell1 prev s = some r →
      s.ptn (P.n - 1) ≤ P.level → Agree P.level s.ptn s.count CE →
      EndInv P.n P.level s.ptn CE → Chain s.count s.ptn P.level P.n cell1 →
      StartF s.ptn P.level cell1 → StartF s.ptn P.level prev → prev ≤ cell1 →
      ∃ CE', trivCellsE P v k cell1 prev { s with count := CE } = some { r with count := CE' } ∧
        Agree P.level r.ptn r.count CE' ∧ EndInv P.n P.level r.ptn CE'
  | 0, cell1, prev, s, r, CE, h, _, hA, hE, _, _, _, _ => by
    rw [trivCells] at h
    split at h
    · cases h
    · cases h
      refine ⟨CE, ?_, hA, hE⟩
      rw [trivCellsE, ite_eq_right (by assumption)]
  | k + 1, cell1, prev, s, r, CE, h, hl, hA, hE, hch, hs1, hsp, hpc => by
    rw [trivCells] at h
    by_cases hc1 : ¬ cell1 < P.n
    · rw [ite_eq_right hc1] at h
      cases h
      exact ⟨CE, by rw [trivCellsE, ite_eq_right hc1], hA, hE⟩
    replace hc1 : cell1 < P.n := by omega
    rw [ite_eq_left hc1] at h
    rw [trivCellsE, ite_eq_left hc1]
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
        exact triv_sim P v k _ prev s r CE h hl hA hE hch' hsn hsp (by omega)
      · rw [ite_eq_right h0] at h ⊢
        refine triv_sim P v k _ prev { s with count := upd s.count prev next } r (upd CE prev next) h hl ?_ ?_ ?_ hsn hsp (by omega)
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
      generalize hsp' : split P v (cell2 + 1 - cell1) s.lab cell1 cell2 = res at h ⊢
      rcases res with _ | ⟨lab, c1, c2⟩
      · cases h
      dsimp only at h ⊢
      obtain ⟨f1, f2, f3⟩ := split_ends P v _ _ _ _ (by omega) _ _ _ hsp'
      have hlab : ({ ({ s with count := CE } : St) with lab := lab } : St) =
          { ({ s with lab := lab } : St) with count := CE } := rfl
      rw [hlab, trivSplitE_eq]
      by_cases hyes : c2 ≥ cell1 ∧ c1 ≤ cell2
      · rw [ite_eq_left hyes]
        dsimp only
        obtain ⟨tp, tc, t2⟩ := trivSplit_yes' P cell1 cell2 next c1 c2 { s with lab := lab } hyes
        generalize trivSplit P cell1 cell2 next c1 c2 { s with lab := lab } = T at tp tc t2 h ⊢
        obtain ⟨T, tprev⟩ := T
        dsimp only at tp tc t2 h ⊢
        subst t2
        obtain ⟨a, rfl⟩ : ∃ a : Nat, c2 = (a : Int) := ⟨c2.toNat, by omega⟩
        obtain rfl : c1 = (a : Int) + 1 := f1
        have ha1 : ((a : Int) + 1).toNat = a + 1 := by omega
        rw [ha1] at tc ⊢
        rw [ha1] at h
        have hac : cell1 ≤ a := by omega
        have hac2 : a < cell2 := by omega
        simp only [Int.toNat_natCast] at tp
        -- the new partition
        have hp' : ∀ j, j ≠ a → T.ptn j = s.ptn j := fun j hj => by
          rw [tp]; exact upd_ne' _ _ _ hj
        have hpa : T.ptn a = P.level := by rw [tp]; exact upd_self' _ _ _
        have hsT1 : StartF T.ptn P.level cell1 :=
          start_frame hs1 fun h0 => hp' _ (by omega)
        have hsTa : StartF T.ptn P.level (a + 1) := .inr (by simp [hpa])
        have hnx1 : cell2 < next.toNat := hbef
        have hsTn : StartF T.ptn P.level next.toNat := by
          rcases hsn with h | h
          · exact .inl h
          · right; rw [hp' _ (by omega)]; exact h
        -- the run of the old cell
        have hrun : ∀ i, cell1 ≤ i → i < cell2 → P.level < s.ptn i := e4
        refine triv_sim P v k _ (a + 1) T r _ h ?_ ?_ ?_ ?_ hsTn hsTa (by omega)
        · by_cases hn1 : P.n - 1 = a
          · rw [hn1, hpa]; exact Int.le_refl _
          · rw [hp' _ hn1]; exact hl
        · -- Agree
          intro j hj
          rw [tc]
          by_cases hj1 : j = cell1
          · subst hj1; rw [upd_self', upd_self']
          rw [upd_ne' _ _ _ hj1, upd_ne' _ _ _ hj1]
          by_cases hja : j = a + 1
          · subst hja; rw [upd_self', upd_self']
          rw [upd_ne' _ _ _ hja, upd_ne' _ _ _ hja]
          have hj0 : StartF s.ptn P.level j :=
            start_frame hj fun h0 => (hp' _ (by omega)).symm
          have hne1 : ¬ (j = cell1 + 1 ∧ (a : Int) ≠ cell1) := by
            rintro ⟨rfl, hne⟩
            exact start_ne hj (c := cell1) (by rw [hp' _ (by omega)]; exact hgt1) rfl
          have hne2 : ¬ (j = a + 1 + 1 ∧ (a : Int) + 1 ≠ cell2) := by
            rintro ⟨rfl, hne⟩
            exact start_ne hj (c := a + 1)
              (by rw [hp' _ (by omega)]; exact hrun _ (by omega) (by omega)) rfl
          rw [← hA j hj0]
          by_cases q1 : (a : Int) + 1 ≠ cell2
          · rw [ite_eq_left q1, upd_ne' _ _ _ (fun h => hne2 ⟨h, q1⟩)]
            by_cases q2 : (a : Int) ≠ cell1
            · rw [ite_eq_left q2, upd_ne' _ _ _ (fun h => hne1 ⟨h, q2⟩)]
            · rw [ite_eq_right q2]
          · rw [ite_eq_right q1]
            by_cases q2 : (a : Int) ≠ cell1
            · rw [ite_eq_left q2, upd_ne' _ _ _ (fun h => hne1 ⟨h, q2⟩)]
            · rw [ite_eq_right q2]
        · -- EndInv
          refine endInv_local (a := cell1) (b := cell2) hE hl hs1 e1
            (fun j hj => hp' j (by omega)) ?_ ?_
          · intro c hc hs hgt
            have hc1' : c + 1 ≠ cell1 := by
              rcases hc with hc | hc
              · exact fun h => start_ne hsT1 hgt h.symm
              · omega
            rw [upd_ne' _ _ _ hc1', upd_ne' _ _ _ (by omega)]
            have r1 : (if (a : Int) ≠ cell1 then upd CE (cell1 + 1) (a : Int) else CE) (c + 1) =
                CE (c + 1) := by
              split
              · exact upd_ne' _ _ _ (by omega)
              · rfl
            split
            · rw [upd_ne' _ _ _ (by omega)]; exact r1
            · exact r1
          · intro c hc1c hc2c hs hcn hgt
            have hcase : c = cell1 ∨ c = a + 1 := by
              rcases hs with h | h
              · omega
              · refine Classical.byContradiction fun hne => ?_
                have := hrun (c - 1) (by omega) (by omega)
                rw [hp' _ (by omega)] at h; omega
            rcases hcase with rfl | rfl
            · have hna : c ≠ a := fun h => by rw [h, hpa] at hgt; omega
              have hce' : cellEnd T.ptn P.level (P.n - c) c = a := by
                refine ce_eq (fun i h1 h2 => ?_) (by rw [hpa]; exact Int.le_refl _) hac (by omega)
                rw [hp' _ (by omega)]; exact hrun i h1 (by omega)
              rw [hce', upd_ne' _ _ _ (by omega), upd_ne' _ _ _ (by omega)]
              have q2 : (a : Int) ≠ c := by omega
              have r1 : (if (a : Int) ≠ c then upd CE (c + 1) (a : Int) else CE) (c + 1) = a := by
                rw [ite_eq_left q2, upd_self']
              split
              · rw [upd_ne' _ _ _ (by omega)]; first | exact r1 | exact upd_self' _ _ _
              · first | exact r1 | exact upd_self' _ _ _
            · have hgt' : P.level < s.ptn (a + 1) := by rw [← hp' _ (by omega)]; exact hgt
              have hna : a + 1 ≠ cell2 := fun h => by rw [h] at hgt'; omega
              have hce' : cellEnd T.ptn P.level (P.n - (a + 1)) (a + 1) = cell2 := by
                refine ce_eq (fun i h1 h2 => ?_) (by rw [hp' _ (by omega)]; exact e3) (by omega)
                  (by omega)
                rw [hp' _ (by omega)]; exact hrun i (by omega) h2
              rw [hce', upd_ne' _ _ _ (by omega), upd_ne' _ _ _ (by omega)]
              have q1 : (a : Int) + 1 ≠ cell2 := by omega
              rw [ite_eq_left q1, upd_self']
        · -- the rest of the old list
          refine hch'.congr (fun j hj => ?_) (fun j hj => hp' j (by omega))
          rw [tc, upd_ne' _ _ _ (by omega), upd_ne' _ _ _ (by omega)]
      · rw [ite_eq_right hyes]
        rw [trivSplit_no' P cell1 cell2 next c1 c2 _ hyes] at h
        exact triv_sim P v k _ cell1 _ r CE h hl hA hE hch' hsn hs1 (by omega)

end Track3.Refine.PureE
