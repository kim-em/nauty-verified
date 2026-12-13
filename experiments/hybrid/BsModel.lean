import NautyVerified.Proofs.Sparse.BestcellSgCore.Model

/-!
# Model facts for `bestcell_sg_core`

Pure facts about `BestcellSgCore`'s scan, clear and counting, used by the loop proofs:

- `scan_spec`: on `Dom`, the scan ends with `2 nnt ≤ n`, starts in `[0, n)`, sizes in `(0, n]`
  and every `NNTCELL` entry `n` or a cell index (`Facts`), and leaves `w3`, `w4` alone;
- `zero_spec`: the clear zeroes `w3`, `w4` on `[i, i + k)` and nothing else;
- the hit pass one neighbour at a time (`hitStep`, `hitPass_succ`) and its invariant `HInv`
  (counts below the number of neighbours seen, every hit cell on the stack, the stack's
  entries cell indices, `hitcells` plus the number of unhit cells equal to `nnt`);
- the stack pass's invariant `SInv` (every remaining hit cell further up the stack), which
  leaves `HITS[0 .. nnt)` zero again.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd i32)

theorem upd_eq_self {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by simp [upd]
theorem upd_ne {α : Type} (f : Nat → α) {i j : Nat} (x : α) (h : j ≠ i) : upd f i x j = f j := by
  simp [upd, h]

theorem i32_id (x : Int) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : i32 x = x := by
  unfold i32; omega

/-! ## The scan -/

/-- An `NNTCELL` value: `n` (a singleton) or a cell index below `t`. -/
def Good (P : Par) (t : Nat) (x : Int) : Prop := x = P.n ∨ (0 ≤ x ∧ x < t)

theorem Good.mono {P : Par} {t t' : Nat} {x : Int} (h : Good P t x) (ht : t ≤ t') : Good P t' x := by
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨h.1, by omega⟩

/-- The scan's invariant at position `i` with `t` cells. -/
structure SInvScan (P : Par) (i t : Nat) (s : St) : Prop where
  t2 : 2 * t ≤ i
  st : ∀ c < t, 0 ≤ s.w1 c ∧ s.w1 c < P.n
  sz : ∀ c < t, 0 < s.w1 (P.n / 2 + c) ∧ s.w1 (P.n / 2 + c) ≤ P.n
  gd : ∀ i' < i, Good P t (s.w2 (P.lab i').toNat)

/-- What the scan establishes. -/
structure Facts (P : Par) (nnt : Nat) (s : St) : Prop where
  t2 : 2 * nnt ≤ P.n
  st : ∀ c < nnt, 0 ≤ s.w1 c ∧ s.w1 c < P.n
  sz : ∀ c < nnt, 0 < s.w1 (P.n / 2 + c) ∧ s.w1 (P.n / 2 + c) ≤ P.n
  gd : ∀ p < P.n, Good P nnt (s.w2 p)

theorem fill_spec {P : Par} (hD : Dom P) (t : Nat) :
    ∀ k j (s : St) j' s', fill P t k j s = some (j', s') → j < P.n →
      (∀ i' < j, Good P (t + 1) (s.w2 (P.lab i').toNat)) →
      j < j' ∧ j' ≤ P.n ∧ s'.w1 = s.w1 ∧ s'.w3 = s.w3 ∧ s'.w4 = s.w4 ∧
        ∀ i' < j', Good P (t + 1) (s'.w2 (P.lab i').toNat) := by
  intro k
  induction k with
  | zero => intro j s j' s' h; cases h
  | succ k ih =>
    intro j s j' s' h hj hg
    have hg' : ∀ i' < j + 1, Good P (t + 1) ((upd s.w2 (P.lab j).toNat (t : Int)) (P.lab i').toNat) := by
      intro i' hi'
      simp only [upd]
      split
      · exact .inr ⟨by omega, by omega⟩
      · rename_i e
        have : i' ≠ j := fun h' => e (by rw [h'])
        exact hg i' (by omega)
    simp only [fill] at h
    split at h
    · rename_i hp
      have hj1 : j + 1 < P.n := by
        have := hD.last
        by_cases e : j + 1 < P.n
        · exact e
        · have : j = P.n - 1 := by omega
          subst this; omega
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih (j + 1) _ j' s' h hj1 hg'
      exact ⟨by omega, a2, a3, a4, a5, a6⟩
    · cases h
      exact ⟨by omega, by omega, rfl, rfl, rfl, hg'⟩

theorem fill_le {P : Par} (hD : Dom P) (t : Nat) :
    ∀ k j (s : St) {j' s'}, fill P t k j s = some (j', s') → j < P.n → j' ≤ P.n := by
  intro k; induction k with
  | zero => intro j s _ _ h; cases h
  | succ k ih =>
    intro j s _ _ h hj
    simp only [fill] at h
    split at h
    · rename_i hp
      have := hD.last
      have hj1 : j + 1 < P.n := by
        by_cases e : j + 1 < P.n
        · exact e
        · have : j = P.n - 1 := by omega
          subst this; omega
      exact ih _ _ h hj1
    · cases h; omega

theorem fill_lt {P : Par} (t : Nat) : ∀ k j (s : St) {j' s'}, fill P t k j s = some (j', s') → j < j' := by
  intro k; induction k with
  | zero => intro j s _ _ h; cases h
  | succ k ih =>
    intro j s _ _ h
    simp only [fill] at h
    split at h
    · have := ih _ _ h; omega
    · cases h; omega

/-- `fill` from a position with `ptn > level` ends at least two past it. -/
theorem fill_two {P : Par} (t : Nat) (k j : Nat) (s : St) {j' s'} (h : fill P t k j s = some (j', s'))
    (hp : P.level < P.ptn j) : j + 2 ≤ j' := by
  cases k with
  | zero => cases h
  | succ k =>
    simp only [fill, if_pos hp] at h
    have := fill_lt t _ _ _ h
    omega

theorem scan_spec {P : Par} (hD : Dom P) :
    ∀ k i t (s : St) t' s', scan P k i t s = some (t', s') → i ≤ P.n → SInvScan P i t s →
      SInvScan P P.n t' s' ∧ s'.w3 = s.w3 ∧ s'.w4 = s.w4 := by
  intro k
  induction k with
  | zero =>
    intro i t s t' s' h hi hI
    simp only [scan] at h
    split at h
    · cases h
    · cases h
      have : i = P.n := by omega
      subst this
      exact ⟨hI, rfl, rfl⟩
  | succ k ih =>
    intro i t s t' s' h hi hI
    simp only [scan] at h
    split at h
    · rename_i hin
      split at h
      · rename_i hp
        split at h
        · rename_i j s1 hf
          have hlast := hD.last
          have hi1 : i + 1 < P.n := by
            by_cases e : i + 1 < P.n
            · exact e
            · have : i = P.n - 1 := by omega
              subst this; omega
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fill_spec hD t _ _ _ _ _ hf hin
            (fun i' hi' => (hI.gd i' hi').mono (by omega))
          have f7 := fill_two t _ _ _ hf hp
          have ht : t + 1 ≤ P.n / 2 := by have := hI.t2; omega
          have g1 : ∀ c < t + 1, 0 ≤ (upd s1.w1 (P.n / 2 + t) ((j - i : Nat) : Int)) c ∧
              (upd s1.w1 (P.n / 2 + t) ((j - i : Nat) : Int)) c < P.n := by
            intro c hc
            rw [upd_ne _ _ (by omega), f3]
            simp only
            by_cases e : c = t
            · subst e; rw [upd_eq_self]; omega
            · rw [upd_ne _ _ e]; exact hI.st c (by omega)
          have g2 : ∀ c < t + 1, 0 < (upd s1.w1 (P.n / 2 + t) ((j - i : Nat) : Int)) (P.n / 2 + c) ∧
              (upd s1.w1 (P.n / 2 + t) ((j - i : Nat) : Int)) (P.n / 2 + c) ≤ P.n := by
            intro c hc
            by_cases e : c = t
            · subst e; rw [upd_eq_self]; omega
            · rw [upd_ne _ _ (by omega), f3]
              simp only
              rw [upd_ne _ _ (by omega)]
              exact hI.sz c (by omega)
          obtain ⟨a1, a2, a3⟩ := ih _ _ _ _ _ h (by omega) ⟨by have := hI.t2; omega, g1, g2, f6⟩
          exact ⟨a1, a2.trans f4, a3.trans f5⟩
        · cases h
      · rename_i hp
        refine ih (i + 1) t { s with w2 := upd s.w2 (P.lab i).toNat P.n } t' s' h (by omega)
          ⟨by have := hI.t2; omega, hI.st, hI.sz, ?_⟩
        intro i' hi'
        simp only [upd]
        split
        · exact .inl rfl
        · rename_i e
          have : i' ≠ i := fun h' => e (by rw [h'])
          exact hI.gd i' (by omega)
    · cases h
      exact ⟨by have : i = P.n := by omega
                subst this; exact hI, rfl, rfl⟩

/-- The scan from the start establishes `Facts`. -/
theorem facts_of_scan {P : Par} (hD : Dom P) {s : St} {nnt s'} (h : scan P (P.n + 1) 0 0 s = some (nnt, s')) :
    Facts P nnt s' ∧ s'.w3 = s.w3 ∧ s'.w4 = s.w4 := by
  obtain ⟨hI, h3, h4⟩ := scan_spec hD _ _ _ _ _ _ h (by omega)
    ⟨by omega, fun c hc => by omega, fun c hc => by omega, fun i' hi' => by omega⟩
  refine ⟨⟨hI.t2, hI.st, hI.sz, ?_⟩, h3, h4⟩
  intro p hp
  obtain ⟨i, hi, e⟩ := hD.onto p hp
  have := hI.gd i hi
  rw [e] at this
  simpa using this

/-! ## The clear -/

theorem zero_spec : ∀ k i (s : St),
    (zero k i s).w1 = s.w1 ∧ (zero k i s).w2 = s.w2 ∧
    (∀ c, (zero k i s).w3 c = if i ≤ c ∧ c < i + k then 0 else s.w3 c) ∧
    (∀ c, (zero k i s).w4 c = if i ≤ c ∧ c < i + k then 0 else s.w4 c)
  | 0, i, s => ⟨rfl, rfl, fun c => by simp only [zero]; split <;> first | rfl | omega,
      fun c => by simp only [zero]; split <;> first | rfl | omega⟩
  | k + 1, i, s => by
    obtain ⟨a1, a2, a3, a4⟩ := zero_spec k (i + 1) { s with w3 := upd s.w3 i 0, w4 := upd s.w4 i 0 }
    refine ⟨a1, a2, fun c => ?_, fun c => ?_⟩
    · rw [zero, a3]; simp only [upd]
      by_cases e : c = i <;> split <;> split <;> simp_all <;> omega
    · rw [zero, a4]; simp only [upd]
      by_cases e : c = i <;> split <;> split <;> simp_all <;> omega

end NautyVerified.Hybrid.BsAsm
