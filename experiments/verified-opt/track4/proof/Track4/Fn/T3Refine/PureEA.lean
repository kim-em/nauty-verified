import Track4.Fn.T3Refine.ModelCE

/-!
# The CT3 model against the old one: the invariant, cell ends, the list build

The simulation between `Model.lean` (old, `run`) and `ModelCE.lean` (new, `runE`): the two
states are equal but for `count`; the two `count`s agree on every cell start (`Agree`; the list
slots of the old proof are cell starts), and the new `count` holds the end of every
nonsingleton cell `c` in `count[c + 1]` (`EndInv`). This file: the definitions, the facts about
`cellEnd`, and the list build (`buildE_sim`).
-/

namespace Track3.Refine.PureE

/-- `j` starts a cell of `ptn` at `L`. -/
def StartF (ptn : Nat → Int) (L : Int) (j : Nat) : Prop := j = 0 ∨ ptn (j - 1) ≤ L

/-- EndInv: every nonsingleton cell start `c < n` has its end in `C (c + 1)`. -/
def EndInv (n : Nat) (L : Int) (ptn C : Nat → Int) : Prop :=
  ∀ c, StartF ptn L c → c < n → L < ptn c → C (c + 1) = (cellEnd ptn L (n - c) c : Int)

/-- The two `count`s agree on every cell start. -/
def Agree (L : Int) (ptn C CE : Nat → Int) : Prop := ∀ j, StartF ptn L j → CE j = C j

/-! ## Cell ends -/

theorem start_ne {ptn : Nat → Int} {L : Int} {j c : Nat} (hj : StartF ptn L j)
    (hc : L < ptn c) : j ≠ c + 1 := by
  rintro rfl
  rcases hj with h | h
  · omega
  · rw [show c + 1 - 1 = c by omega] at h; omega

theorem ce_ge (f : Nat → Int) (L : Int) : ∀ fuel j, j ≤ cellEnd f L fuel j
  | 0, j => Nat.le_refl _
  | fuel + 1, j => by
    rw [cellEnd]; split
    · have := ce_ge f L fuel (j + 1); omega
    · exact Nat.le_refl _

theorem ce_props (f : Nat → Int) (L : Int) {e : Nat} (he : f e ≤ L) :
    ∀ fuel j, j ≤ e → e < j + fuel →
      j ≤ cellEnd f L fuel j ∧ cellEnd f L fuel j ≤ e ∧ f (cellEnd f L fuel j) ≤ L ∧
        ∀ i, j ≤ i → i < cellEnd f L fuel j → L < f i
  | 0, j, h1, h2 => absurd h2 (by omega)
  | fuel + 1, j, h1, h2 => by
    rw [cellEnd]
    by_cases hj : f j > L
    · rw [ite_eq_left hj]
      have hje : j ≠ e := fun h => by subst h; omega
      obtain ⟨a, b, c, d⟩ := ce_props f L he fuel (j + 1) (by omega) (by omega)
      refine ⟨by omega, b, c, fun i hi1 hi2 => ?_⟩
      by_cases hij : i = j
      · subst hij; exact hj
      · exact d i (by omega) hi2
    · rw [ite_eq_right hj]
      exact ⟨Nat.le_refl _, h1, by omega, fun i h1 h2 => absurd h2 (by omega)⟩

theorem ce_spec {ptn : Nat → Int} {L : Int} {n c : Nat} (hl : ptn (n - 1) ≤ L) (hc : c < n) :
    c ≤ cellEnd ptn L (n - c) c ∧ cellEnd ptn L (n - c) c < n ∧
      ptn (cellEnd ptn L (n - c) c) ≤ L ∧ ∀ i, c ≤ i → i < cellEnd ptn L (n - c) c → L < ptn i := by
  obtain ⟨a, b, c', d⟩ := ce_props ptn L hl (n - c) c (by omega) (by omega)
  exact ⟨a, by omega, c', d⟩

theorem ce_eq {f : Nat → Int} {L : Int} {j e fuel : Nat} (hrun : ∀ i, j ≤ i → i < e → L < f i)
    (he : f e ≤ L) (hje : j ≤ e) (hf : e < j + fuel) : cellEnd f L fuel j = e := by
  obtain ⟨a, b, c, d⟩ := ce_props f L he fuel j hje hf
  refine Classical.byContradiction fun hne => ?_
  have := hrun _ a (by omega)
  omega

theorem ce_congr (f g : Nat → Int) (L : Int) :
    ∀ fuel j, (∀ i, j ≤ i → i ≤ cellEnd f L fuel j → f i = g i) →
      cellEnd f L fuel j = cellEnd g L fuel j
  | 0, _, _ => rfl
  | fuel + 1, j, h => by
    have hj := h j (Nat.le_refl _) (ce_ge _ _ _ _)
    rw [cellEnd, cellEnd, ← hj]
    split
    · rename_i hgt
      refine ce_congr f g L fuel (j + 1) fun i h1 h2 => h i (by omega) ?_
      rw [cellEnd, ite_eq_left hgt]; exact h2
    · rfl

/-- A cell starting before the start `x` ends before `x`. -/
theorem ce_before {ptn : Nat → Int} {L : Int} {n c x : Nat} (hl : ptn (n - 1) ≤ L) (hc : c < n)
    (hx : StartF ptn L x) (hcx : c < x) : cellEnd ptn L (n - c) c < x := by
  obtain ⟨-, -, -, h4⟩ := ce_spec hl hc
  refine Classical.byContradiction fun hne => ?_
  rcases hx with hx | hx
  · omega
  · have := h4 (x - 1) (by omega) (by omega); omega

/-- `cellEnd` of a cell is the same for `ptn'` agreeing with `ptn` on the cell. -/
theorem ce_frame {ptn ptn' : Nat → Int} {L : Int} {n c : Nat}
    (h : ∀ i, c ≤ i → i ≤ cellEnd ptn L (n - c) c → ptn' i = ptn i) :
    cellEnd ptn' L (n - c) c = cellEnd ptn L (n - c) c :=
  (ce_congr ptn ptn' L _ _ fun i h1 h2 => (h i h1 h2).symm).symm

/-- The loaded end: under EndInv, `endAt` returns the cell end. -/
theorem endAt_eq {P : Par} {ptn C : Nat → Int} {c : Nat} (hE : EndInv P.n P.level ptn C)
    (hl : ptn (P.n - 1) ≤ P.level) (hs : StartF ptn P.level c) (hc : c < P.n)
    (hgt : P.level < ptn c) : endAt P C c = some (cellEnd ptn P.level (P.n - c) c) := by
  obtain ⟨e1, e2, e3, -⟩ := ce_spec hl hc
  have hne : c ≠ cellEnd ptn P.level (P.n - c) c := fun h => by rw [← h] at e3; omega
  unfold endAt
  rw [hE c hs hc hgt, ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast]

/-! ## Preserving `EndInv` across one processed cell -/

/-- One cell `[a, b]` processed: `ptn` changes only inside `[a, b)`, and `count[c+1]` is kept for
every nonsingleton start outside the cell; inside, EndInv is given. -/
theorem endInv_local {n : Nat} {L : Int} {ptn ptn' C C' : Nat → Int} {a b : Nat}
    (hE : EndInv n L ptn C) (hl : ptn (n - 1) ≤ L) (ha : StartF ptn L a)
    (hab : a ≤ b) (hptn : ∀ j, (j < a ∨ b ≤ j) → ptn' j = ptn j)
    (hC : ∀ c, (c < a ∨ b < c) → StartF ptn' L c → L < ptn' c → C' (c + 1) = C (c + 1))
    (hin : ∀ c, a ≤ c → c ≤ b → StartF ptn' L c → c < n → L < ptn' c →
      C' (c + 1) = (cellEnd ptn' L (n - c) c : Int)) :
    EndInv n L ptn' C' := by
  intro c hs hc hgt
  by_cases hcab : a ≤ c ∧ c ≤ b
  · exact hin c hcab.1 hcab.2 hs hc hgt
  have hout : c < a ∨ b < c := by omega
  have hpc : ptn' c = ptn c := hptn c (by omega)
  have hs0 : StartF ptn L c := by
    rcases hs with h | h
    · exact .inl h
    · right; rw [← hptn (c - 1) (by omega)]; exact h
  rw [hC c hout hs hgt, hE c hs0 hc (by omega)]
  congr 1
  rcases hout with h | h
  · have hlt := ce_before hl hc ha h
    exact (ce_frame fun i h1 h2 => hptn i (by omega)).symm
  · exact (ce_frame fun i h1 h2 => hptn i (by omega)).symm

/-! ## The list build -/

theorem buildE_sim (P : Par) (ptn : Nat → Int) (hl : ptn (P.n - 1) ≤ P.level) :
    ∀ (k cell1 prev : Nat) (C CE : Nat → Int), P.n ≤ cell1 + k →
      StartF ptn P.level cell1 → StartF ptn P.level prev →
      Agree P.level ptn C CE →
      (∀ c, c < cell1 → StartF ptn P.level c → c < P.n → P.level < ptn c →
        CE (c + 1) = (cellEnd ptn P.level (P.n - c) c : Int)) →
      Agree P.level ptn (build P ptn k cell1 prev C) (buildE P ptn k cell1 prev CE) ∧
        EndInv P.n P.level ptn (buildE P ptn k cell1 prev CE)
  | 0, cell1, prev, C, CE, hk, _, _, hA, hE => ⟨hA, fun c hs hc hgt => hE c (by omega) hs hc hgt⟩
  | k + 1, cell1, prev, C, CE, hk, hs1, hsp, hA, hE => by
    simp only [build, buildE]
    by_cases hc1 : cell1 < P.n
    · rw [ite_eq_left hc1, ite_eq_left hc1]
      obtain ⟨e1, e2, e3, e4⟩ := ce_spec hl hc1
      generalize hce : cellEnd ptn P.level (P.n - cell1) cell1 = cell2 at e1 e2 e3 e4
      have hs2 : StartF ptn P.level (cell2 + 1) := .inr (by simpa using e3)
      by_cases h12 : cell1 = cell2
      · subst h12
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        refine buildE_sim P ptn hl k _ prev C CE (by omega) hs2 hsp hA fun c hc hs hcn hgt => ?_
        by_cases hcc : c < cell1
        · exact hE c hcc hs hcn hgt
        · have : c = cell1 := by
            rcases hs with h | h
            · omega
            · refine Classical.byContradiction fun hne => ?_; have := e4 (c - 1) (by omega) (by omega); omega
          subst this; omega
      · have hgt1 : P.level < ptn cell1 := e4 cell1 (Nat.le_refl _) (by omega)
        rw [ite_eq_left h12]
        -- positions written only by `buildE`: `cell1 + 1`, not a start
        have hA1 : Agree P.level ptn C (upd CE (cell1 + 1) (cell2 : Int)) := fun j hj => by
          have := start_ne hj hgt1
          simp only [upd, ite_eq_right this]; exact hA j hj
        have hE1 : ∀ c, c < cell2 + 1 → StartF ptn P.level c → c < P.n → P.level < ptn c →
            upd CE (cell1 + 1) (cell2 : Int) (c + 1) = (cellEnd ptn P.level (P.n - c) c : Int) := by
          intro c hc hs hcn hgt
          by_cases hcc : c < cell1
          · simp only [upd, ite_eq_right (show c + 1 ≠ cell1 + 1 by omega)]
            exact hE c hcc hs hcn hgt
          · have : c = cell1 := by
              rcases hs with h | h
              · omega
              · refine Classical.byContradiction fun hne => ?_; have := e4 (c - 1) (by omega) (by omega); omega
            subst this
            simp [upd, hce]
        by_cases h0 : cell1 ≠ 0
        · rw [ite_eq_left ⟨h12, h0⟩, ite_eq_left h0]
          refine buildE_sim P ptn hl k _ cell1 _ _ (by omega) hs2 hs1 ?_ ?_
          · intro j hj
            simp only [upd]
            split
            · rfl
            · split
              · rfl
              · exact hA1 j hj
          · intro c hc hs hcn hgt
            have h1 := start_ne hs1 hgt
            have h2 := start_ne hsp hgt
            simp only [upd, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
            exact hE1 c hc hs hcn hgt
        · rw [ite_eq_right (fun h => h0 h.2), ite_eq_right h0]
          exact buildE_sim P ptn hl k _ prev _ _ (by omega) hs2 hsp hA1 hE1
    · rw [ite_eq_right hc1, ite_eq_right hc1]
      exact ⟨hA, fun c hs hc hgt => hE c (by omega) hs hc hgt⟩

/-- `buildE` from `runE`'s start: the `count`s agree on the starts and EndInv holds. -/
theorem buildE_init (P : Par) (ptn : Nat → Int) (hl : ptn (P.n - 1) ≤ P.level) (C : Nat → Int) :
    Agree P.level ptn (build P ptn P.n 0 0 (upd C 0 P.n)) (buildE P ptn P.n 0 0 (upd C 0 P.n)) ∧
      EndInv P.n P.level ptn (buildE P ptn P.n 0 0 (upd C 0 P.n)) :=
  buildE_sim P ptn hl P.n 0 0 _ _ (by omega) (.inl rfl) (.inl rfl) (fun _ _ => rfl)
    (fun c hc => absurd hc (by omega))

end Track3.Refine.PureE
