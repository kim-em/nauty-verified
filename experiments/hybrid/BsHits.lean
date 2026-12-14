import BsModel

/-!
# The counting of `bestcell_sg_count`, one step at a time

`hitPass` one neighbour at a time (`hp_skip`, `hp_push`, `hp_inc`) with its invariant `HInv`:
the counts of cells `c < nnt` are in `[0, q]` after `q` neighbours, every hit cell is on the
stack, the stack's entries are cell indices, and `hitcells` plus the number of unhit cells
(`zc`) is `nnt` (so a push happens below `nnt`). `stackPass` one entry at a time (`sp_step`)
with its invariant `KInv`, which ends with `HITS[0 .. nnt)` zero again.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd i32)

/-! ## Counting unhit cells -/

/-- The number of `c < k` with `M c = 0`. -/
def zc (M : Nat → Int) : Nat → Nat
  | 0 => 0
  | k + 1 => zc M k + if M k = 0 then 1 else 0

theorem zc_le (M : Nat → Int) : ∀ k, zc M k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by have := zc_le M k; simp only [zc]; split <;> omega

theorem zc_pos (M : Nat → Int) : ∀ k c, c < k → M c = 0 → 1 ≤ zc M k
  | 0, c, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, c, h, h0 => by
    simp only [zc]
    by_cases e : c = k
    · subst e; simp [h0]
    · have := zc_pos M k c (by omega) h0; omega

theorem zc_upd_out (M : Nat → Int) (i : Nat) (x : Int) : ∀ k, k ≤ i → zc (upd M i x) k = zc M k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [zc, zc_upd_out M i x k (by omega), upd, if_neg (show k ≠ i by omega)]

theorem zc_upd_nz (M : Nat → Int) (i : Nat) (x : Int) (h1 : M i ≠ 0) (h2 : x ≠ 0) :
    ∀ k, zc (upd M i x) k = zc M k
  | 0 => rfl
  | k + 1 => by
    simp only [zc, zc_upd_nz M i x h1 h2 k, upd]
    by_cases e : k = i
    · subst e; simp [h1, h2]
    · simp [e]

theorem zc_upd_hit (M : Nat → Int) (i : Nat) (x : Int) (h1 : M i = 0) (h2 : x ≠ 0) :
    ∀ k, i < k → zc (upd M i x) k + 1 = zc M k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    show zc (upd M i x) k + (if upd M i x k = 0 then 1 else 0) + 1 = zc M k + (if M k = 0 then 1 else 0)
    by_cases e : k = i
    · subst e
      rw [zc_upd_out M k x k (Nat.le_refl _), upd_eq_self]
      simp [h1, h2]
    · rw [upd_ne _ _ e]
      have := zc_upd_hit M i x h1 h2 k (by omega)
      omega

/-! ## The hit pass -/

theorem hp_skip (P : Par) (w2 M : Nat → Int) (k p hc : Nat) (h : w2 (P.e p).toNat = P.n) :
    hitPass P w2 (k + 1) p (M, hc) = hitPass P w2 k (p + 1) (M, hc) := by
  simp [hitPass, h]

theorem hp_push (P : Par) (w2 M : Nat → Int) (k p hc : Nat) (h : w2 (P.e p).toNat ≠ P.n)
    (h0 : M (w2 (P.e p).toNat).toNat = 0) :
    hitPass P w2 (k + 1) p (M, hc) = hitPass P w2 k (p + 1)
      (upd (upd M (P.n / 2 + hc) (w2 (P.e p).toNat)) (w2 (P.e p).toNat).toNat
        (i32 (upd M (P.n / 2 + hc) (w2 (P.e p).toNat) (w2 (P.e p).toNat).toNat + 1)), hc + 1) := by
  simp only [hitPass, ne_eq, h, not_false_eq_true, ↓reduceIte, h0]

theorem hp_inc (P : Par) (w2 M : Nat → Int) (k p hc : Nat) (h : w2 (P.e p).toNat ≠ P.n)
    (h0 : M (w2 (P.e p).toNat).toNat ≠ 0) :
    hitPass P w2 (k + 1) p (M, hc) = hitPass P w2 k (p + 1)
      (upd M (w2 (P.e p).toNat).toNat (i32 (M (w2 (P.e p).toNat).toNat + 1)), hc) := by
  simp only [hitPass, ne_eq, h, not_false_eq_true, ↓reduceIte, h0]

/-- The hit pass's invariant after `q` neighbours. -/
structure HInv (P : Par) (nnt q : Nat) (M : Nat → Int) (hc : Nat) : Prop where
  cnt : hc + zc M nnt = nnt
  bnd : ∀ c < nnt, 0 ≤ M c ∧ M c ≤ q
  onstk : ∀ c < nnt, M c ≠ 0 → ∃ h < hc, M (P.n / 2 + h) = c
  stk : ∀ h < hc, 0 ≤ M (P.n / 2 + h) ∧ M (P.n / 2 + h) < nnt

theorem HInv.init (P : Par) (nnt : Nat) (M : Nat → Int) (h0 : ∀ c < nnt, M c = 0) : HInv P nnt 0 M 0 := by
  refine ⟨?_, fun c hc => by rw [h0 c hc]; omega, fun c hc e => absurd (h0 c hc) e, fun h hh => absurd hh (by omega)⟩
  have : ∀ k, k ≤ nnt → zc M k = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp only [zc, ih (by omega), h0 k (by omega)]; simp
  rw [this nnt (Nat.le_refl _)]; omega

theorem HInv.mono {P : Par} {nnt q M hc} (h : HInv P nnt q M hc) : HInv P nnt (q + 1) M hc :=
  ⟨h.cnt, fun c hc' => ⟨(h.bnd c hc').1, by have := (h.bnd c hc').2; omega⟩, h.onstk, h.stk⟩

theorem HInv.hc_le {P : Par} {nnt q M hc} (h : HInv P nnt q M hc) : hc ≤ nnt := by
  have := h.cnt; omega

/-- A push keeps the invariant (`c` unhit, `2 nnt ≤ n`). -/
theorem HInv.push {P : Par} {nnt q M hc} (h : HInv P nnt q M hc) (hn : 2 * nnt ≤ P.n) (c : Nat) (hcl : c < nnt)
    (h0 : M c = 0) :
    HInv P nnt (q + 1) (upd (upd M (P.n / 2 + hc) (c : Int)) c 1) (hc + 1) ∧ hc < nnt := by
  have hz := zc_pos M nnt c hcl h0
  have hlt : hc < nnt := by have := h.cnt; omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hlt⟩
  · have e1 := zc_upd_out M (P.n / 2 + hc) (c : Int) nnt (by omega)
    have e2 := zc_upd_hit (upd M (P.n / 2 + hc) (c : Int)) c 1 (by rw [upd_ne _ _ (by omega)]; exact h0)
      (by decide) nnt hcl
    have := h.cnt
    omega
  · intro c' hc'
    by_cases e : c' = c
    · subst e; rw [upd_eq_self]; omega
    · rw [upd_ne _ _ e, upd_ne _ _ (by omega)]
      have := h.bnd c' hc'; omega
  · intro c' hc' hne
    by_cases e : c' = c
    · subst e
      exact ⟨hc, by omega, by rw [upd_ne _ _ (by omega), upd_eq_self]⟩
    · rw [upd_ne _ _ e, upd_ne _ _ (by omega)] at hne
      obtain ⟨h', hh', he⟩ := h.onstk c' hc' hne
      exact ⟨h', by omega, by rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)]; exact he⟩
  · intro h' hh'
    rw [upd_ne _ _ (by omega)]
    by_cases e : h' = hc
    · subst e; rw [upd_eq_self]; omega
    · rw [upd_ne _ _ (by omega)]; exact h.stk h' (by omega)

/-- A repeated hit keeps the invariant (`c` hit, `q < 2 ^ 31`). -/
theorem HInv.inc {P : Par} {nnt q M hc} (h : HInv P nnt q M hc) (hn : 2 * nnt ≤ P.n) (c : Nat) (hc' : c < nnt)
    (h0 : M c ≠ 0) :
    HInv P nnt (q + 1) (upd M c (M c + 1)) hc := by
  have b := h.bnd c hc'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zc_upd_nz M c _ h0 (by omega)]; exact h.cnt
  · intro c' hc''
    by_cases e : c' = c
    · subst e; rw [upd_eq_self]; omega
    · rw [upd_ne _ _ e]; have := h.bnd c' hc''; omega
  · intro c' hc'' hne
    by_cases e : c' = c
    · subst e
      obtain ⟨h', hh', he⟩ := h.onstk c' hc'' h0
      exact ⟨h', hh', by rw [upd_ne _ _ (by omega)]; exact he⟩
    · rw [upd_ne _ _ e] at hne
      obtain ⟨h', hh', he⟩ := h.onstk c' hc'' hne
      exact ⟨h', hh', by rw [upd_ne _ _ (by omega)]; exact he⟩
  · intro h' hh'
    rw [upd_ne _ _ (by have := hh'; have := h.hc_le; omega)]
    exact h.stk h' hh'

/-! ## The stack pass -/

theorem sp_step (P : Par) (w1 M : Nat → Int) (k h cnt : Nat) :
    stackPass P w1 (k + 1) h (M, cnt) =
      stackPass P w1 k (h + 1) (upd M (M (P.n / 2 + h)).toNat 0,
        if M (M (P.n / 2 + h)).toNat < w1 (P.n / 2 + (M (P.n / 2 + h)).toNat) then cnt + 1 else cnt) := rfl

/-- The stack pass's invariant at entry `h`. -/
structure KInv (P : Par) (nnt hc : Nat) (M : Nat → Int) (h cnt : Nat) : Prop where
  h_le : h ≤ hc
  cnt_le : cnt ≤ h
  bnd : ∀ c < nnt, 0 ≤ M c ∧ M c < 2 ^ 31
  onstk : ∀ c < nnt, M c ≠ 0 → ∃ h', h ≤ h' ∧ h' < hc ∧ M (P.n / 2 + h') = c
  stk : ∀ h' < hc, 0 ≤ M (P.n / 2 + h') ∧ M (P.n / 2 + h') < nnt

theorem KInv.of_hinv {P : Par} {nnt q M hc} (hI : HInv P nnt q M hc) (hq : q < 2 ^ 31) : KInv P nnt hc M 0 0 :=
  ⟨Nat.zero_le _, Nat.le_refl _, fun c hc' => ⟨(hI.bnd c hc').1, by have := (hI.bnd c hc').2; omega⟩,
    fun c hc' hne => by obtain ⟨h', hh', he⟩ := hI.onstk c hc' hne; exact ⟨h', Nat.zero_le _, hh', he⟩, hI.stk⟩

theorem KInv.step {P : Par} {nnt hc M h cnt} (hK : KInv P nnt hc M h cnt) (hn : 2 * nnt ≤ P.n) (hh : h < hc)
    (b : Bool) :
    KInv P nnt hc (upd M (M (P.n / 2 + h)).toNat 0) (h + 1) (if b then cnt + 1 else cnt) := by
  have hs := hK.stk h hh
  have hcl : (M (P.n / 2 + h)).toNat < nnt := by omega
  refine ⟨by omega, by have := hK.cnt_le; split <;> omega, ?_, ?_, ?_⟩
  · intro c hc'
    simp only [upd]; split
    · omega
    · exact hK.bnd c hc'
  · intro c hc' hne
    simp only [upd] at hne
    split at hne
    · exact absurd rfl hne
    · rename_i e
      obtain ⟨h', h1, h2, h3⟩ := hK.onstk c hc' hne
      have : h' ≠ h := by
        rintro rfl; apply e; rw [h3]; simp
      refine ⟨h', by omega, h2, ?_⟩
      rw [upd_ne _ _ (by omega)]; exact h3
  · intro h' hh'
    rw [upd_ne _ _ (by omega)]
    exact hK.stk h' hh'

theorem KInv.done {P : Par} {nnt hc M cnt} (hK : KInv P nnt hc M hc cnt) : ∀ c < nnt, M c = 0 := by
  intro c hc'
  by_cases e : M c = 0
  · exact e
  · obtain ⟨h', h1, h2, -⟩ := hK.onstk c hc' e
    omega

end NautyVerified.Hybrid.BsAsm
