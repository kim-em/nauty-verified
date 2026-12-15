import Track4.Fn.T3Targetcell.TcRW1w
import Track4.Fn.T3Targetcell.PureRow

/-!
# Wv's model fact: the window `d` is "some cell vertex's adjacency differs from `lab[st]`'s"

For a window row (`WRow`: range `[lo, hi]`, fill `ws'` from the cleared words), the model's
`s1 ≠ 0 ∧ s2 ≠ 0` (W5 over `[lo, hi]`) holds iff some position `i ∈ [st, e]` of the cell has
`adj r lab[i] ≠ adj r lab[st]`.
-/

namespace Track3.Targetcell

open Pure (wClear_spec winWords_spec ne_zero_iff and_bit_ne bit_eq)
open NautyVerified.Spec (bitAt getMsbD_bitAt)

attribute [local instance low] Classical.propDecidable

theorem addElt_getMsbD (ws : Nat → BitVec 64) (c w b : Nat) (hb : b < 64) :
    (addElt ws c w).getMsbD b = ((ws w).getMsbD b || decide (c = 64 * w + b)) := by
  simp only [addElt, upd]
  by_cases e : w = c / 64
  · subst e
    rw [if_pos rfl, BitVec.getMsbD_or, bit_eq, getMsbD_bitAt (Nat.mod_lt _ (by decide)) hb]
    congr 1
    apply decide_eq_decide.mpr; omega
  · rw [if_neg e]
    have : decide (c = 64 * w + b) = false := decide_eq_false (by omega)
    rw [this, Bool.or_false]

/-- W3's model: the fill adds exactly the cell `j .. e`'s vertices. -/
theorem wFill_bits (P : TP) (e : Nat) (hpe : ¬ P.ptn e > P.level) :
    ∀ (k j : Nat) (ws ws' : Nat → BitVec 64), j ≤ e →
      (∀ i, j ≤ i → i < e → P.ptn i > P.level) → wFill P.par k j ws = some ws' →
      ∀ w b, b < 64 → (ws' w).getMsbD b =
        ((ws w).getMsbD b || decide (∃ i, j ≤ i ∧ i ≤ e ∧ (P.lab i).toNat = 64 * w + b)) := by
  intro k
  induction k with
  | zero => intro j ws ws' _ _ h; simp [wFill] at h
  | succ k ih =>
    intro j ws ws' hje hpt hw w b hb
    simp only [wFill, TP.par_lab, TP.par_ptn, TP.par_level] at hw
    by_cases hc : P.ptn j > P.level
    · simp only [hc, ↓reduceIte] at hw
      have hje' : j < e := by
        rcases Nat.lt_or_ge j e with h | h
        · exact h
        · exact absurd (show j = e by omega ▸ hc) hpe
      rw [ih (j + 1) _ ws' (by omega) (fun i h1 h2 => hpt i (by omega) h2) hw w b hb,
        addElt_getMsbD _ _ _ _ hb, Bool.or_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨i, h1, h2, h3⟩)
        · exact ⟨j, Nat.le_refl _, by omega, h⟩
        · exact ⟨i, by omega, h2, h3⟩
      · rintro ⟨i, h1, h2, h3⟩
        by_cases ei : i = j
        · subst ei; exact .inl h3
        · exact .inr ⟨i, by omega, h2, h3⟩
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hw
      subst hw
      have hje' : j = e := by
        rcases Nat.lt_or_ge j e with h | h
        · exact absurd (hpt j (Nat.le_refl _) h) hc
        · omega
      subst hje'
      rw [addElt_getMsbD _ _ _ _ hb]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro h; exact ⟨j, Nat.le_refl _, Nat.le_refl _, h⟩
      · rintro ⟨i, h1, h2, h3⟩; have : i = j := by omega
        subst this; exact h3

/-- A cell vertex is `< 64 * (hi + 1)` and its word is in the window. -/
theorem wv_model (P : TP) (s : St) (hF : Fx P) {v2 st e lo hi : Nat} {ws' : Nat → BitVec 64}
    (hW : WRow P s v2 st e lo hi ws') (hpst : P.ptn st > P.level) (r : Nat) :
    ((winWords P.par ws' r hi (hi + 1 - lo) lo 0 0).1 ≠ 0 ∧
        (winWords P.par ws' r hi (hi + 1 - lo) lo 0 0).2 ≠ 0) ↔
      ∃ i, st ≤ i ∧ i ≤ e ∧
        adj P.par r (P.lab i).toNat ≠ adj P.par r (P.lab st).toNat := by
  have hcell := wRange_wend P hW.wend hW.range
  have hen := hW.wend.2.1
  have hpt : ∀ i, st ≤ i → i < e → P.ptn i > P.level := by
    intro i h1 h2
    by_cases h : i = st
    · subst h; exact hpst
    · exact hW.wend.2.2.2 i (by omega) h2
  have hb := wFill_bits P e hW.wend.2.2.1 P.n st _ ws' (Nat.le_of_lt hW.wend.1) hpt hW.fill
  have hz : ∀ w, lo ≤ w → w ≤ hi → ∀ b < 64, (ws' w).getMsbD b =
      decide (∃ i, st ≤ i ∧ i ≤ e ∧ (P.lab i).toNat = 64 * w + b) := by
    intro w h1 h2 b hb'
    rw [hb w b hb', wClear_spec hi (hi + 1 - lo) lo s.ws (Nat.le_refl _) w, if_pos ⟨h1, h2⟩]
    simp
  have hs := winWords_spec P.par ws' r hi (hi + 1 - lo) lo 0 0 (Nat.le_refl _)
  -- one side: some cell vertex with `adj = x`
  have side : ∀ (f : BitVec 64 → BitVec 64), (∀ y b, b < 64 → (f y).getMsbD b = !(y.getMsbD b) ∨
        ∀ y b, b < 64 → (f y).getMsbD b = y.getMsbD b) → True := fun _ _ => trivial
  clear side
  have key : ∀ (q : Bool),
      (∃ w', lo ≤ w' ∧ w' ≤ hi ∧ ws' w' &&& (if q then P.par.g (P.par.m * r + w')
          else ~~~P.par.g (P.par.m * r + w')) ≠ 0) ↔
        ∃ i, st ≤ i ∧ i ≤ e ∧ adj P.par r (P.lab i).toNat = q := by
    intro q
    constructor
    · rintro ⟨w, h1, h2, h3⟩
      rw [ne_zero_iff] at h3
      obtain ⟨b, hb', h4⟩ := h3
      rw [BitVec.getMsbD_and, hz w h1 h2 b hb', Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨⟨i, i1, i2, i3⟩, h5⟩ := h4
      refine ⟨i, i1, i2, ?_⟩
      simp only [adj, and_bit_ne, show (P.lab i).toNat / 64 = w by omega,
        show (P.lab i).toNat % 64 = b by omega]
      cases q
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getMsbD_not, hb', decide_true,
          Bool.true_and, Bool.not_eq_true'] at h5
        exact h5
      · simpa using h5
    · rintro ⟨i, i1, i2, i3⟩
      have hc := hcell i i1 i2
      refine ⟨(P.lab i).toNat / 64, hc.1, hc.2, ?_⟩
      rw [ne_zero_iff]
      refine ⟨(P.lab i).toNat % 64, Nat.mod_lt _ (by decide), ?_⟩
      rw [BitVec.getMsbD_and, hz _ hc.1 hc.2 _ (Nat.mod_lt _ (by decide)), Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨⟨i, i1, i2, by omega⟩, ?_⟩
      simp only [adj, and_bit_ne] at i3
      cases q
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getMsbD_not, Nat.mod_lt _ (show 0 < 64 by decide),
          decide_true, Bool.true_and, i3, Bool.not_false]
      · simpa using i3
  rw [hs.1, hs.2]
  simp only [ne_eq, not_true_eq_false, false_or]
  have k1 := key true
  have k2 := key false
  simp only [↓reduceIte, Bool.false_eq_true] at k1 k2
  simp only [ne_eq] at k1 k2
  rw [k1, k2]
  constructor
  · rintro ⟨⟨i, i1, i2, i3⟩, ⟨j, j1, j2, j3⟩⟩
    cases h : adj P.par r (P.lab st).toNat
    · exact ⟨i, i1, i2, by rw [i3]; simp⟩
    · exact ⟨j, j1, j2, by rw [j3]; simp⟩
  · rintro ⟨i, i1, i2, i3⟩
    have hse : st ≤ e := Nat.le_of_lt hW.wend.1
    cases h : adj P.par r (P.lab st).toNat
    · rw [h] at i3
      exact ⟨⟨i, i1, i2, by simpa using i3⟩, ⟨st, Nat.le_refl _, hse, h⟩⟩
    · rw [h] at i3
      exact ⟨⟨st, Nat.le_refl _, hse, h⟩, ⟨i, i1, i2, by simpa using i3⟩⟩

end Track3.Targetcell
