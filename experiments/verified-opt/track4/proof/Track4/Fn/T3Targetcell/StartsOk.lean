import Track4.Fn.T3Targetcell.Fast

/-!
# `StartsOk`: the model's S loop collects starts of nonsingleton cells (agent KD)

Proved directly on `Model.starts`/`Model.cellEnd` (no Hex-level detour): along the loop,
`2 nnt ≤ i ≤ n`, and every start `s` found has `ptn[s] > level` and its cell end `j` satisfies
`s < j < n` (since `ptn[n-1] ≤ level`), so `s + 1 < n` and the next position is `j + 1 ≥ s + 2`.
-/

namespace Track3.Targetcell

/-- `cellEnd` returns the first position `≥ j` with `ptn ≤ level`. -/
private theorem cellEnd_facts (Q : Par) :
    ∀ (k j j' : Nat), cellEnd Q k j = some j' →
      j ≤ j' ∧ ¬ Q.ptn j' > Q.level ∧ ∀ x, j ≤ x → x < j' → Q.ptn x > Q.level := by
  intro k
  induction k with
  | zero =>
    intro j j' h
    simp only [cellEnd] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hp
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, hp, fun x h1 h2 => absurd h2 (by omega)⟩
  | succ k ih =>
    intro j j' h
    simp only [cellEnd] at h
    split at h
    · rename_i hp
      obtain ⟨h1, h2, h3⟩ := ih (j + 1) j' h
      refine ⟨by omega, h2, fun x hx1 hx2 => ?_⟩
      by_cases hx : x = j
      · subst hx; exact hp
      · exact h3 x (by omega) hx2
    · rename_i hp
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, hp, fun x h1 h2 => absurd h2 (by omega)⟩

/-- The S loop's invariant. -/
private theorem starts_inv (Q : Par) (hlast : ¬ Q.ptn (Q.n - 1) > Q.level) :
    ∀ (k i nnt : Nat) (wp : Nat → Int) (nnt' : Nat) (wp' : Nat → Int),
      starts Q k i nnt wp = some (nnt', wp') → 2 * nnt ≤ i → i ≤ Q.n →
      (∀ v < nnt, 0 ≤ wp v ∧ wp v + 1 < Q.n ∧ Q.ptn (wp v).toNat > Q.level) →
      2 * nnt' ≤ Q.n ∧ ∀ v < nnt', 0 ≤ wp' v ∧ wp' v + 1 < Q.n ∧ Q.ptn (wp' v).toNat > Q.level := by
  intro k
  induction k with
  | zero =>
    intro i nnt wp nnt' wp' h h1 h2 h3
    simp only [starts] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, h3⟩
  | succ k ih =>
    intro i nnt wp nnt' wp' h h1 h2 h3
    simp only [starts] at h
    split at h
    · rename_i hi
      split at h
      · rename_i hp
        split at h
        · exact absurd h (by simp)
        · rename_i j hj
          obtain ⟨hj1, hj2, hj3⟩ := cellEnd_facts Q _ _ _ hj
          have hji : j ≠ i := by rintro rfl; exact hj2 hp
          have hjn : j < Q.n := by
            refine Nat.lt_of_not_le fun hc => hlast (hj3 (Q.n - 1) (by omega) (by omega))
          refine ih (j + 1) (nnt + 1) _ nnt' wp' h (by omega) (by omega) ?_
          intro v hv
          simp only [upd]
          split
          · refine ⟨by omega, by omega, ?_⟩
            rw [Int.toNat_natCast]; exact hp
          · exact h3 v (by omega)
      · exact ih (i + 1) nnt wp nnt' wp' h (by omega) (by omega) h3
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, h3⟩

/-- **`StartsOk`** proved. -/
theorem startsOk_ok : StartsOk := by
  intro P wp wp' nnt hfx h
  have hlast : ¬ P.par.ptn (P.par.n - 1) > P.par.level := by
    have := hfx.ptnLast
    simp only [TP.par_ptn, TP.par_n, TP.par_level]
    omega
  have := starts_inv P.par hlast P.n 0 0 wp nnt wp' h (by omega) (by simp) (fun v hv => by omega)
  simpa using this

end Track3.Targetcell
