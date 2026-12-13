import Track4.Fn.T3Refine.PureEB

/-!
# The CT3 model against the old one: one nontrivial cell and the fragment walk

`ntCell_E`: `ntCell` does not read `count` outside the counts it writes (the members of the
cell), so on a state with another `count` it returns the same state but `count`, which is the
member counts on the cell and the other `count` elsewhere; it changes `ptn` only inside the
cell (the group scan writes `level` at group ends inside `[cell1, cell2)`). `relinkE_sim`: the
fragment walk with the stored ends against the old one.
-/

namespace Track3.Refine.PureE

/-! ## The member loop -/

theorem ov_eq {C1 C D : Nat → Int} {i k : Nat} {c : Int}
    (h2 : ∀ j, ¬ (i + 1 ≤ j ∧ j < i + 1 + k) → C1 j = upd C i c j) :
    (fun j => if i + 1 ≤ j ∧ j < i + 1 + k then C1 j else upd D i c j) =
      (fun j => if i ≤ j ∧ j < i + (k + 1) then C1 j else D j) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_right (by omega), ite_eq_left (by omega), h2 j (by omega), upd_self', upd_self']
  · by_cases hr : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left hr, ite_eq_left (by omega)]
    · rw [ite_eq_right hr, ite_eq_right (by omega), upd_ne' _ _ _ hj]

theorem members_overlay (P : Par) (ws : Nat → BitVec 64) (sp : Spl) (lab : Nat → Int)
    (cell1 : Nat) :
    ∀ k i (C D B : Nat → Int) (bmin bmax : Nat) C1 B1 x y,
      members P ws sp lab cell1 k i C B bmin bmax = some (C1, B1, x, y) →
      members P ws sp lab cell1 k i D B bmin bmax =
          some ((fun j => if i ≤ j ∧ j < i + k then C1 j else D j), B1, x, y) ∧
        ∀ j, ¬ (i ≤ j ∧ j < i + k) → C1 j = C j
  | 0, i, C, D, B, bmin, bmax, C1, B1, x, y, h => by
    rw [members] at h ⊢
    cases h
    have e : (fun j => if i ≤ j ∧ j < i + 0 then C j else D j) = D := by
      funext j; rw [ite_eq_right (by omega)]
    exact ⟨by rw [e], fun _ _ => rfl⟩
  | k + 1, i, C, D, B, bmin, bmax, C1, B1, x, y, h => by
    rw [members] at h ⊢
    dsimp only at h ⊢
    by_cases hc : vcount P ws sp (lab i).toNat > P.n + 1
    · rw [ite_eq_left hc] at h; cases h
    rw [ite_eq_right hc] at h ⊢
    by_cases hi : i = cell1
    · rw [ite_eq_left hi] at h ⊢
      obtain ⟨h1, h2⟩ := members_overlay P ws sp lab cell1 k (i + 1) _
        (upd D i (vcount P ws sp (lab i).toNat : Int)) _ _ _ _ _ _ _ h
      refine ⟨by rw [h1, ov_eq h2], fun j hj => ?_⟩
      rw [h2 j (by omega), upd_ne' _ _ _ (by omega)]
    · rw [ite_eq_right hi] at h ⊢
      obtain ⟨h1, h2⟩ := members_overlay P ws sp lab cell1 k (i + 1) _
        (upd D i (vcount P ws sp (lab i).toNat : Int)) _ _ _ _ _ _ _ h
      refine ⟨by rw [h1, ov_eq h2], fun j hj => ?_⟩
      rw [h2 j (by omega), upd_ne' _ _ _ (by omega)]

theorem members_nonneg (P : Par) (ws : Nat → BitVec 64) (sp : Spl) (lab : Nat → Int)
    (cell1 : Nat) :
    ∀ k i (C B : Nat → Int) (bmin bmax : Nat) C1 B1 x y, cell1 ≤ i → (i = cell1 → 0 < k) →
      (cell1 < i → ∀ j, bmin ≤ j → j ≤ bmax → 0 ≤ B j) →
      members P ws sp lab cell1 k i C B bmin bmax = some (C1, B1, x, y) →
      ∀ j, x ≤ j → j ≤ y → 0 ≤ B1 j
  | 0, i, C, B, bmin, bmax, C1, B1, x, y, hi, hk, hw, h => by
    rw [members] at h
    cases h
    exact hw (by have := hk; omega)
  | k + 1, i, C, B, bmin, bmax, C1, B1, x, y, hi, hk, hw, h => by
    rw [members] at h
    dsimp only at h
    by_cases hc : vcount P ws sp (lab i).toNat > P.n + 1
    · rw [ite_eq_left hc] at h; cases h
    rw [ite_eq_right hc] at h
    generalize vcount P ws sp (lab i).toNat = c at h
    by_cases hic : i = cell1
    · rw [ite_eq_left hic] at h
      refine members_nonneg P ws sp lab cell1 k (i + 1) _ _ c c _ _ _ _ (by omega)
        (fun h => by omega) (fun _ j h1 h2 => ?_) h
      rw [show j = c by omega, upd_self']; decide
    · rw [ite_eq_right hic] at h
      have hw' := hw (by omega)
      have hZ : ∀ j, min bmin c ≤ j → j ≤ max bmax c →
          0 ≤ members.zeroUp (members.zeroDown B bmin c) bmax c j := by
        intro j h1 h2
        unfold members.zeroUp members.zeroDown
        by_cases q1 : bmax < j ∧ j ≤ c
        · rw [ite_eq_left q1]; decide
        rw [ite_eq_right q1]
        by_cases q2 : c ≤ j ∧ j < bmin
        · rw [ite_eq_left q2]; decide
        rw [ite_eq_right q2]
        exact hw' j (by omega) (by omega)
      refine members_nonneg P ws sp lab cell1 k (i + 1) _ _ _ _ _ _ _ _ (by omega)
        (fun h => by omega) (fun _ j h1 h2 => ?_) h
      by_cases hjc : j = c
      · subst hjc; rw [upd_self']
        have := hZ j (by omega) (by omega); omega
      · rw [upd_ne' _ _ _ hjc]; exact hZ j h1 h2

/-! ## The group scan writes `ptn` only inside the cell -/

theorem scanStep_frame (L : Int) (cell1 cell2 i : Nat) (S : Scan) (hc : (cell1 : Int) ≤ S.c1)
    (hb : 0 ≤ S.bucket i) :
    (cell1 : Int) ≤ (scanStep L cell1 cell2 i S).c1 ∧
      (∀ j, j ≠ i → (scanStep L cell1 cell2 i S).bucket j = S.bucket j) ∧
      ∀ j, (j < cell1 ∨ cell2 ≤ j) → (scanStep L cell1 cell2 i S).ptn j = S.ptn j := by
  unfold scanStep
  dsimp only
  by_cases hb0 : S.bucket i = 0
  · rw [ite_eq_left hb0]; exact ⟨hc, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [ite_eq_right hb0]
  repeat' split
  all_goals refine ⟨by dsimp only; omega, fun j hj => by dsimp only; exact upd_ne' _ _ _ hj,
    fun j hj => ?_⟩
  all_goals dsimp only
  all_goals first | rfl | (apply upd_ne'; omega)

theorem scan_frame (L : Int) (cell1 cell2 : Nat) :
    ∀ k i (S : Scan), (cell1 : Int) ≤ S.c1 → (∀ j, i ≤ j → j < i + k → 0 ≤ S.bucket j) →
      ∀ j, (j < cell1 ∨ cell2 ≤ j) → (scan L cell1 cell2 k i S).ptn j = S.ptn j
  | 0, _, _, _, _ => fun _ _ => rfl
  | k + 1, i, S, hc, hb => fun j hj => by
    rw [scan]
    obtain ⟨h1, h2, h3⟩ := scanStep_frame L cell1 cell2 i S hc (hb i (Nat.le_refl _) (by omega))
    rw [scan_frame L cell1 cell2 k (i + 1) _ h1 (fun j' hj1 hj2 => by
      rw [h2 j' (by omega)]; exact hb j' (by omega) (by omega)) j hj, h3 j hj]

theorem place_congr {C C' lab : Nat → Int} :
    ∀ k i (B W : Nat → Int), (∀ j, i ≤ j → j < i + k → C j = C' j) →
      place C lab k i B W = place C' lab k i B W
  | 0, _, _, _, _ => rfl
  | k + 1, i, B, W, h => by
    rw [place, place, h i (Nat.le_refl _) (by omega)]
    exact place_congr k (i + 1) _ _ fun j h1 h2 => h j (by omega) (by omega)

/-! ## One nontrivial cell -/

theorem ntCell_E (P : Par) (sp : Spl) {c e : Nat} {s s' : St} {b : Bool} (hce : c ≤ e)
    (h : ntCell P sp c e s = some (s', b)) (D : Nat → Int) :
    ntCell P sp c e { s with count := D } =
        some ({ s' with count := fun j => if c ≤ j ∧ j < c + (e + 1 - c) then s'.count j else D j },
          b) ∧
      (∀ j, ¬ (c ≤ j ∧ j < c + (e + 1 - c)) → s'.count j = s.count j) ∧
      (∀ j, (j < c ∨ e ≤ j) → s'.ptn j = s.ptn j) ∧ (b = false → s'.ptn = s.ptn) := by
  unfold ntCell at h ⊢
  generalize hm : members P s.ws sp s.lab c (e + 1 - c) c s.count s.bucket 0 0 = M at h
  rcases M with _ | ⟨C1, B1, x, y⟩
  · cases h
  obtain ⟨hD, hout⟩ := members_overlay P s.ws sp s.lab c (e + 1 - c) c s.count D s.bucket 0 0
    C1 B1 x y hm
  have hnn := members_nonneg P s.ws sp s.lab c (e + 1 - c) c s.count s.bucket 0 0 C1 B1 x y
    (Nat.le_refl _) (fun _ => by omega) (fun h => absurd h (by omega)) hm
  dsimp only at h ⊢
  rw [hD]
  dsimp only
  by_cases hxy : x = y
  · rw [ite_eq_left hxy] at h ⊢
    cases h
    exact ⟨rfl, hout, fun _ _ => rfl, fun _ => rfl⟩
  · rw [ite_eq_right hxy] at h ⊢
    cases h
    rw [place_congr (C' := C1) _ _ _ _ fun j h1 h2 => by rw [ite_eq_left ⟨h1, h2⟩]]
    refine ⟨rfl, hout, fun j hj => ?_, fun h => absurd h (by simp)⟩
    exact scan_frame P.level c e _ _ _ (Int.le_refl _)
      (fun j h1 h2 => hnn j h1 (by omega)) j hj

/-! ## The fragment walk -/

theorem relinkE_sim (P : Par) (ptn : Nat → Int) (cell1 cell2 : Nat) (next : Int)
    (hl : ptn (P.n - 1) ≤ P.level) (hc2 : cell2 < P.n) (hstop : ptn cell2 ≤ P.level) :
    ∀ K c1 prev (C CE : Nat → Int), cell2 + 1 ≤ c1 + K → StartF ptn P.level c1 →
      StartF ptn P.level prev → prev ≤ cell2 → Agree P.level ptn C CE →
      (∀ c, cell1 ≤ c → c < c1 → StartF ptn P.level c → c < P.n → P.level < ptn c →
        CE (c + 1) = (cellEnd ptn P.level (P.n - c) c : Int)) →
      (relinkE P ptn cell1 cell2 next K c1 prev CE).2 = (relink P ptn cell1 cell2 next K c1 prev C).2 ∧
      StartF ptn P.level (relink P ptn cell1 cell2 next K c1 prev C).2 ∧
      (relink P ptn cell1 cell2 next K c1 prev C).2 ≤ cell2 ∧
      Agree P.level ptn (relink P ptn cell1 cell2 next K c1 prev C).1
        (relinkE P ptn cell1 cell2 next K c1 prev CE).1 ∧
      (∀ c, cell1 ≤ c → c ≤ cell2 → StartF ptn P.level c → c < P.n → P.level < ptn c →
        (relinkE P ptn cell1 cell2 next K c1 prev CE).1 (c + 1) =
          (cellEnd ptn P.level (P.n - c) c : Int)) ∧
      (∀ j, ¬ StartF ptn P.level j → (j ≤ c1 ∨ cell2 < j) →
        (relinkE P ptn cell1 cell2 next K c1 prev CE).1 j = CE j) ∧
      (∀ j, cell2 < j → (relink P ptn cell1 cell2 next K c1 prev C).1 j = C j)
  | 0, c1, prev, C, CE, hK, hs1, hsp, hp2, hA, hE => by
    exact ⟨rfl, hsp, hp2, hA, fun c h1 h2 => hE c h1 (by omega), fun _ _ _ => rfl, fun _ _ => rfl⟩
  | K + 1, c1, prev, C, CE, hK, hs1, hsp, hp2, hA, hE => by
    rw [relink, relinkE]
    by_cases hc1 : ¬ c1 ≤ cell2
    · rw [ite_eq_right hc1, ite_eq_right hc1]
      exact ⟨rfl, hsp, hp2, hA, fun c h1 h2 => hE c h1 (by omega), fun _ _ _ => rfl,
        fun _ _ => rfl⟩
    replace hc1 : c1 ≤ cell2 := by omega
    rw [ite_eq_left hc1, ite_eq_left hc1]
    dsimp only
    have hc1n : c1 < P.n := by omega
    obtain ⟨e1, e2, e3, e4⟩ := ce_spec hl hc1n
    have hbef := ce_before hl hc1n (x := cell2 + 1) (.inr (by simpa using hstop)) (by omega)
    generalize hce : cellEnd ptn P.level (P.n - c1) c1 = c2 at e1 e2 e3 e4 hbef
    have hs2 : StartF ptn P.level (c2 + 1) := .inr (by simpa using e3)
    -- the starts in `(c1, c2]`: none
    have hnone : ∀ c, c1 < c → c ≤ c2 → ¬ StartF ptn P.level c := fun c h1 h2 hs => by
      rcases hs with h | h
      · omega
      · have := e4 (c - 1) (by omega) (by omega); omega
    by_cases h12 : c1 = c2
    · subst h12
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := relinkE_sim P ptn cell1 cell2 next hl hc2 hstop K
        (c1 + 1) prev C CE (by omega) hs2 hsp hp2 hA (fun c h1 h2 hs hcn hgt => by
          by_cases hcc : c < c1
          · exact hE c h1 hcc hs hcn hgt
          · rw [show c = c1 by omega] at hgt
            have := e4 c1 (Nat.le_refl _); omega)
      exact ⟨r1, r2, r3, r4, r5, fun j hj hj' => r6 j hj (by omega), r7⟩
    · have hgt1 : P.level < ptn c1 := e4 c1 (Nat.le_refl _) (by omega)
      have hA1 : Agree P.level ptn C (upd CE (c1 + 1) (c2 : Int)) := fun j hj => by
        rw [upd_ne' _ _ _ (start_ne hj hgt1)]; exact hA j hj
      have hE1 : ∀ c, cell1 ≤ c → c < c2 + 1 → StartF ptn P.level c → c < P.n →
          P.level < ptn c → upd CE (c1 + 1) (c2 : Int) (c + 1) =
            (cellEnd ptn P.level (P.n - c) c : Int) := by
        intro c h1 hc hs hcn hgt
        by_cases hcc : c < c1
        · rw [upd_ne' _ _ _ (by omega)]; exact hE c h1 hcc hs hcn hgt
        · have : c = c1 := Classical.byContradiction fun hne => hnone c (by omega) (by omega) hs
          subst this
          rw [upd_self', hce]
      by_cases h1c : c1 ≠ cell1
      · rw [ite_eq_left (show c1 ≠ c2 ∧ c1 ≠ cell1 from ⟨h12, h1c⟩), ite_eq_left (show c1 ≠ c2 from h12)]
        rw [ite_eq_left h1c]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := relinkE_sim P ptn cell1 cell2 next hl hc2 hstop K
          (c2 + 1) c1 (upd (upd C c1 next) prev (c1 : Int))
          (upd (upd (upd CE (c1 + 1) (c2 : Int)) c1 next) prev (c1 : Int))
          (by omega) hs2 hs1 hc1 (fun j hj => by
            simp only [upd]; split
            · rfl
            · split
              · rfl
              · exact hA1 j hj) (fun c h1 hc hs hcn hgt => by
            rw [upd_ne' _ _ _ (Ne.symm (start_ne hsp hgt)),
              upd_ne' _ _ _ (Ne.symm (start_ne hs1 hgt))]
            exact hE1 c h1 hc hs hcn hgt)
        refine ⟨r1, r2, r3, r4, r5, fun j hj hj' => ?_, fun j hj => ?_⟩
        · rw [r6 j hj (by omega)]
          have h1 : j ≠ prev := fun h => hj (h ▸ hsp)
          have h2 : j ≠ c1 := fun h => hj (h ▸ hs1)
          rw [upd_ne' _ _ _ h1, upd_ne' _ _ _ h2, upd_ne' _ _ _ (by omega)]
        · rw [r7 j hj, upd_ne' _ _ _ (by omega), upd_ne' _ _ _ (by omega)]
      · rw [ite_eq_right (show ¬ (c1 ≠ c2 ∧ c1 ≠ cell1) from fun h => h1c h.2),
          ite_eq_left (show c1 ≠ c2 from h12)]
        rw [ite_eq_right h1c]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := relinkE_sim P ptn cell1 cell2 next hl hc2 hstop K
          (c2 + 1) prev C _ (by omega) hs2 hsp hp2 hA1 hE1
        refine ⟨r1, r2, r3, r4, r5, fun j hj hj' => ?_, r7⟩
        rw [r6 j hj (by omega), upd_ne' _ _ _ (by omega)]

/-- The tail of a cell that did not split links nothing. -/
theorem relink_unsplit' (P : Par) (ptn : Nat → Int) {c e : Nat} (next : Int) (C : Nat → Int)
    (hce : c ≤ e) (hq : cellEnd ptn P.level (P.n - c) c = e) :
    relink P ptn c e next (e + 1 - c) c c C = (C, c) := by
  obtain ⟨k, hk⟩ : ∃ k, e + 1 - c = k + 1 := ⟨e - c, by omega⟩
  rw [hk, relink, ite_eq_left hce]
  dsimp only
  rw [hq, ite_eq_right (by omega)]
  cases k with
  | zero => rfl
  | succ k => rw [relink, ite_eq_right (by omega)]

end Track3.Refine.PureE
