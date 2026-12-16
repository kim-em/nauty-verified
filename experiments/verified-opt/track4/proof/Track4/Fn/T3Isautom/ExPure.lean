import Track4.Fn.T3Isautom.ExModel

/-!
# `t3_iaex`'s fast path computes the old answer (`runE_eq_run`)

`rows1_spec` (phase 1: the moved rows), `mloop_bits`/`mask_bits` (the moved-point mask),
`bits2_spec`, `rows2_spec`, `words2_spec` (phase 2; all set-based, so the visit order does not
matter), `phase2_iff` (phase 2 is the second conjunct of `pair_cover`), and `runE_spec`.
-/

namespace Track3.Isautom

open BitVec
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

theorem rows1_spec (P : Par) (hnm : P.n ≤ 64 * P.m) : ∀ fuel i, P.n - i < fuel →
    ∃ b, rows1 P i fuel = some b ∧
      (b = true ↔ ∀ v, i ≤ v → v < P.n → moved P v = true → RowW P v) := by
  intro fuel
  induction fuel with
  | zero => intro i h; omega
  | succ fuel ih =>
    intro i hf
    rw [rows1]
    by_cases hi : P.n ≤ i
    · rw [ite_eq_left hi]
      exact ⟨true, rfl, by simp only [true_iff]; intro v h1 h2; omega⟩
    · rw [ite_eq_right hi]
      by_cases hm : moved P i = false
      · rw [ite_eq_left hm]
        obtain ⟨b, hb, hiff⟩ := ih (i + 1) (by omega)
        refine ⟨b, hb, hiff.trans ?_⟩
        constructor
        · intro h v hv1 hv2 hmv
          by_cases hvi : v = i
          · subst hvi; rw [hm] at hmv; exact absurd hmv (by simp)
          · exact h v (by omega) hv2 hmv
        · intro h v hv1 hv2 hmv; exact h v (by omega) hv2 hmv
      · rw [ite_eq_right hm]
        have hmt : moved P i = true := by simpa using hm
        have hle := mu_le (first P i)
        obtain ⟨b0, hb0, hiff0⟩ := bits_spec P i (65 * P.m) (i / 64) (first P i) (by omega)
          (by omega)
        rw [hb0]
        have hrow := hiff0.trans (first_pending P (show i < 64 * P.m by omega))
        cases b0 with
        | false =>
          refine ⟨false, rfl, ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          intro h
          have := hrow.2 (h i (Nat.le_refl _) (by omega) hmt)
          simp at this
        | true =>
          obtain ⟨b, hb, hiff⟩ := ih (i + 1) (by omega)
          refine ⟨b, hb, hiff.trans ?_⟩
          constructor
          · intro h v hv1 hv2 hmv
            by_cases hvi : v = i
            · subst hvi; exact hrow.1 rfl
            · exact h v (by omega) hv2 hmv
          · intro h v hv1 hv2 hmv; exact h v (by omega) hv2 hmv

theorem mloop_bits (P : Par) (w lim : Nat) (hlim : lim ≤ 64 * w + 64) :
    ∀ fuel jj acc, lim - jj ≤ fuel → 64 * w ≤ jj → ∀ j < 64,
      (mloop P lim jj acc fuel).getMsbD j =
        (acc.getMsbD j || (decide (jj ≤ 64 * w + j) && decide (64 * w + j < lim) &&
          moved P (64 * w + j))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro jj acc hf _ j _
    rw [mloop]
    have : (decide (jj ≤ 64 * w + j) && decide (64 * w + j < lim)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [this]
  | succ fuel ih =>
    intro jj acc hf hjj j hj
    rw [mloop]
    by_cases hl : lim ≤ jj
    · rw [ite_eq_left hl]
      have : (decide (jj ≤ 64 * w + j) && decide (64 * w + j < lim)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [this]
    · rw [ite_eq_right hl, ih (jj + 1) _ (by omega) (by omega) j hj, getMsbD_or]
      have hb : (if moved P jj = true then bit jj else 0#64).getMsbD j =
          (decide (64 * w + j = jj) && moved P jj) := by
        by_cases hm : moved P jj = true
        · simp only [hm, ite_true, Bool.and_true, getMsbD_bit _ hj, decide_eq_decide]; omega
        · simp [hm]
      rw [hb]
      by_cases he : 64 * w + j = jj
      · subst he
        have hlt : 64 * w + j < lim := by omega
        simp [hlt]
        intro h; omega
      · simp only [he, decide_false, Bool.false_and, Bool.or_false]
        have h1 : decide (jj + 1 ≤ 64 * w + j) = decide (jj ≤ 64 * w + j) := by
          simp only [decide_eq_decide]; omega
        rw [h1]

theorem mask_bits (P : Par) (w : Nat) {j : Nat} (hj : j < 64) :
    (mask P w).getMsbD j = (decide (64 * w + j < P.n) && moved P (64 * w + j)) := by
  unfold mask
  rw [mloop_bits P w (lim2 P w) (by unfold lim2; omega) 64 (64 * w) 0#64 (by unfold lim2; omega)
    (Nat.le_refl _) j hj]
  have h1 : decide (64 * w + j < lim2 P w) = decide (64 * w + j < P.n) := by
    unfold lim2; simp only [decide_eq_decide]; omega
  simp [h1]

theorem mask_ne_lt (P : Par) (w : Nat) (h : mask P w ≠ 0#64) : 64 * w < P.n := by
  apply Classical.byContradiction
  intro hc
  apply h
  apply eq_of_getMsbD_eq
  intro j hj
  rw [mask_bits P w hj, getMsbD_zero]
  have : decide (64 * w + j < P.n) = false := by simp; omega
  simp [this]

theorem bits2_spec (P : Par) (i w : Nat) : ∀ fuel x, mu x < fuel →
    ∃ b, bits2 P i w x fuel = some b ∧
      (b = true ↔ ∀ j < 64, x.getMsbD j = true → maps P i (64 * w + j) = true) := by
  intro fuel
  induction fuel with
  | zero => intro x h; omega
  | succ fuel ih =>
    intro x hf
    rw [bits2]
    by_cases hx : x = 0#64
    · subst hx; rw [ite_eq_left rfl]
      exact ⟨true, rfl, by simp⟩
    · rw [ite_eq_right hx]
      have hb := lo_lt hx
      have hset := getMsbD_lo hx
      by_cases hm : maps P i (64 * w + lo x) = true
      · rw [ite_eq_left hm]
        have hlt := mu_clear_lt hx
        obtain ⟨b, hb', hiff⟩ := ih (x &&& (x - 1#64)) (by omega)
        refine ⟨b, hb', hiff.trans ?_⟩
        constructor
        · intro h1 j hj h
          by_cases hjb : j = lo x
          · rw [hjb]; exact hm
          · apply h1 j hj
            rw [getMsbD_clear_lo hx hj, h]; simp [hjb]
        · intro h1 j hj h
          rw [getMsbD_clear_lo hx hj] at h
          simp only [Bool.and_eq_true] at h
          exact h1 j hj h.1
      · rw [ite_eq_right hm]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h1
        exact hm (h1 _ hb hset)

theorem R_word2 (P : Par) (v w j : Nat) (hj : j < 64) :
    R P v (64 * w + j) = (P.g (P.m * v + w)).getMsbD j := by
  unfold R
  rw [show (64 * w + j) / 64 = w by omega, show (64 * w + j) % 64 = j by omega]

theorem xw_bits (P : Par) (w : Nat) (Mw : BitVec 64) (v : Nat) {j : Nat} (hj : j < 64) :
    (xw P w Mw v).getMsbD j =
      (R P v (64 * w + j) && Mw.getMsbD j && (decide (v < 64 * w) || decide (v % 64 < j))) := by
  rw [R_word2 P v w j hj]
  unfold xw
  by_cases hv : v < 64 * w
  · simp [hv, getMsbD_and]
  · simp only [hv, ite_false, getMsbD_and, getMsbD_after v hj, decide_false, Bool.false_or]
    cases (P.g (P.m * v + w)).getMsbD j <;> cases Mw.getMsbD j <;> simp

theorem rows2_spec (P : Par) (w : Nat) (Mw : BitVec 64) (lim : Nat) (hlim : 64 * w ≤ lim) :
    ∀ fuel i, lim - i < fuel →
    ∃ b, rows2 P w Mw lim i fuel = some b ∧
      (b = true ↔ ∀ v, i ≤ v → v < lim → ∀ j < 64, (xw P w Mw v).getMsbD j = true →
        maps P v (64 * w + j) = true) := by
  intro fuel
  induction fuel with
  | zero => intro i h; omega
  | succ fuel ih =>
    intro i hf
    rw [rows2]
    by_cases hi : 64 * w ≤ i ∧ lim ≤ i
    · rw [ite_eq_left hi]; exact ⟨true, rfl, by simp only [true_iff]; intro v h1 h2; omega⟩
    · rw [ite_eq_right hi]
      have hil : i < lim := by omega
      by_cases hx : xw P w Mw i = 0#64
      · rw [ite_eq_left hx]
        obtain ⟨b, hb, hiff⟩ := ih (i + 1) (by omega)
        refine ⟨b, hb, hiff.trans ?_⟩
        constructor
        · intro h v hv1 hv2 j hj hxj
          by_cases hvi : v = i
          · subst hvi; rw [hx] at hxj; simp at hxj
          · exact h v (by omega) hv2 j hj hxj
        · intro h v hv1 hv2; exact h v (by omega) hv2
      · rw [ite_eq_right hx]
        have hle := mu_le (xw P w Mw i)
        obtain ⟨b0, hb0, hiff0⟩ := bits2_spec P i w 65 (xw P w Mw i) (by omega)
        rw [hb0]
        cases b0 with
        | false =>
          refine ⟨false, rfl, ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          intro h
          have := hiff0.2 (h i (Nat.le_refl _) hil)
          simp at this
        | true =>
          obtain ⟨b, hb, hiff⟩ := ih (i + 1) (by omega)
          refine ⟨b, hb, hiff.trans ?_⟩
          constructor
          · intro h v hv1 hv2
            by_cases hvi : v = i
            · subst hvi; exact hiff0.1 rfl
            · exact h v (by omega) hv2
          · intro h v hv1 hv2; exact h v (by omega) hv2

/-- Phase 2 passes word `w`. -/
def Ph2 (P : Par) (w : Nat) : Prop :=
  mask P w ≠ 0#64 → ∀ v < lim2 P w, ∀ j < 64, (xw P w (mask P w) v).getMsbD j = true →
    maps P v (64 * w + j) = true

theorem words2_spec (P : Par) : ∀ fuel w, P.m - w < fuel →
    ∃ b, words2 P w fuel = some b ∧ (b = true ↔ ∀ w', w ≤ w' → w' < P.m → Ph2 P w') := by
  intro fuel
  induction fuel with
  | zero => intro w h; omega
  | succ fuel ih =>
    intro w hf
    rw [words2]
    by_cases hw : P.m ≤ w
    · rw [ite_eq_left hw]; exact ⟨true, rfl, by simp only [true_iff]; intro v h1 h2; omega⟩
    · rw [ite_eq_right hw]
      by_cases hz : mask P w = 0#64
      · rw [ite_eq_left hz]
        obtain ⟨b, hb, hiff⟩ := ih (w + 1) (by omega)
        refine ⟨b, hb, hiff.trans ?_⟩
        constructor
        · intro h w' h1 h2
          by_cases he : w' = w
          · subst he; intro hne; exact absurd hz hne
          · exact h w' (by omega) h2
        · intro h w' h1 h2; exact h w' (by omega) h2
      · rw [ite_eq_right hz]
        have hn := mask_ne_lt P w hz
        obtain ⟨b0, hb0, hiff0⟩ := rows2_spec P w (mask P w) (lim2 P w) (by unfold lim2; omega)
          (P.n + 1) 0 (by unfold lim2; omega)
        rw [hb0]
        have hrow : b0 = true ↔ Ph2 P w := by
          rw [hiff0]; constructor
          · intro h _ v hv; exact h v (Nat.zero_le _) hv
          · intro h v _ hv; exact h hz v hv
        cases b0 with
        | false =>
          refine ⟨false, rfl, ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          intro h
          have := hrow.2 (h w (Nat.le_refl _) (by omega))
          simp at this
        | true =>
          obtain ⟨b, hb, hiff⟩ := ih (w + 1) (by omega)
          refine ⟨b, hb, hiff.trans ?_⟩
          constructor
          · intro h w' h1 h2
            by_cases he : w' = w
            · subst he; exact hrow.1 rfl
            · exact h w' (by omega) h2
          · intro h w' h1 h2; exact h w' (by omega) h2

/-- **Phase 2 is the second conjunct of the pair cover** (any visit order). -/
theorem phase2_iff (P : Par) (hnm : P.n ≤ 64 * P.m) :
    (∀ w < P.m, Ph2 P w) ↔
      (∀ v < P.n, ∀ q, v < q → q < P.n → moved P q = true → R P v q = true →
        maps P v q = true) := by
  constructor
  · intro h v hv q hq1 hq2 hmq hRq
    have hj : q % 64 < 64 := Nat.mod_lt _ (by omega)
    have hq : q = 64 * (q / 64) + q % 64 := by omega
    have hw : q / 64 < P.m := by omega
    have hmb : (mask P (q / 64)).getMsbD (q % 64) = true := by
      rw [mask_bits P _ hj, ← hq]; simp [hq2, hmq]
    have hne : mask P (q / 64) ≠ 0#64 := by
      intro h0; rw [h0] at hmb; simp at hmb
    have hvl : v < lim2 P (q / 64) := by unfold lim2; omega
    have hx : (xw P (q / 64) (mask P (q / 64)) v).getMsbD (q % 64) = true := by
      rw [xw_bits P _ _ v hj, ← hq, hRq, hmb]
      by_cases hv64 : v < 64 * (q / 64)
      · simp [hv64]
      · have : v % 64 < q % 64 := by omega
        simp [this]
    have := h _ hw hne v hvl _ hj hx
    rwa [← hq] at this
  · intro h w hw hne v hv j hj hx
    rw [xw_bits P w _ v hj, mask_bits P w hj] at hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨hR, hqn, hmq⟩, hord⟩ := hx
    have hvl : v < P.n := by unfold lim2 at hv; omega
    have hvq : v < 64 * w + j := by
      rcases hord with h1 | h1
      · omega
      · unfold lim2 at hv; omega
    exact h v hvl _ hvq hqn hmq hR

/-- **The fast path decides the full check**. -/
theorem runE_spec (P : Par) (hnm : P.n ≤ 64 * P.m)
    (hR : ∀ v < P.n, ∀ q < 64 * P.m, R P v q = true → q < P.n) :
    ∃ b, runE P = some b ∧ (b = true ↔ ∀ v < P.n, RowW P v) := by
  obtain ⟨b1, hb1, hi1⟩ := rows1_spec P hnm (P.n + 1) 0 (by omega)
  unfold runE
  rw [hb1]
  cases b1 with
  | false =>
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro h
    have := hi1.2 (fun v _ hv hm => ((pair_cover P hnm hR).1 h).1 v hv hm)
    simp at this
  | true =>
    obtain ⟨b2, hb2, hi2⟩ := words2_spec P (P.m + 1) 0 (by omega)
    refine ⟨b2, hb2, ?_⟩
    rw [hi2, pair_cover P hnm hR, ← phase2_iff P hnm]
    constructor
    · intro h
      exact ⟨fun v hv hm => hi1.1 rfl v (Nat.zero_le _) hv hm,
        fun w hw => h w (Nat.zero_le _) hw⟩
    · intro h w _ hw; exact h.2 w hw

/-- **The fast path returns the old routine's answer.** -/
theorem runE_eq_run (P : Par) (hnm : P.n ≤ 64 * P.m)
    (hR : ∀ v < P.n, ∀ q < 64 * P.m, R P v q = true → q < P.n) : runE P = run P := by
  obtain ⟨b, hb, hiff⟩ := runE_spec P hnm hR
  obtain ⟨b', hb', hiff'⟩ := rows_spec P hnm (P.n + 1) 0 (by omega)
  have e : run P = some b' := hb'
  rw [hb, e]
  congr 1
  apply Bool.eq_iff_iff.2
  rw [hiff, hiff']
  constructor
  · intro h v _ hv; exact h v hv
  · intro h v hv; exact h v (Nat.zero_le _) hv

/-- The rows are sets of vertices `< n` (from the contract's `SetRep`). -/
theorem rows_lt {n : Nat} (P : Par) (hn : P.n = n) (rows : Array (VSet n))
    (hrep : ∀ v < n, SetRep (fun k => P.g (P.m * v + k)) P.m rows[v]!) :
    ∀ v < P.n, ∀ q < 64 * P.m, R P v q = true → q < P.n := by
  intro v hv q hq h
  have e := (hrep v (hn ▸ hv)).2 q hq
  have h' : rows[v]!.mem q = true := by rw [← e]; exact h
  exact hn ▸ VSet.mem_lt h'

end Track3.Isautom
