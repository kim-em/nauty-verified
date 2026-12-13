import Track4.Fn.T3Refine.NcSplitPure
import Track4.Fn.T3Refine.PureNtA

/-!
# The member loop's result on a nonsingleton cell (K5)

From `members ... = some (C, B, bmin, bmax)` on `[cell1, cell2]`: the new counts lie in
`[bmin, bmax]` inside the cell and are unchanged outside, and `B` holds the multiplicities on
`[bmin, bmax]`.
-/

namespace Track3.Refine.Nc

open Track3.Refine.Pure (mult mult_succ members_rest foldl_min_le' le_foldl_max')

theorem occ_mult (f : Nat → Int) (v : Nat) : ∀ k i, occ f v i k = mult f i k v
  | 0, i => by simp [occ, mult]
  | k + 1, i => by rw [occ, mult_succ, occ_mult f v k (i + 1)]

/-- What the scan and placement need of the member loop. -/
structure MemOK (n : Nat) (count : Nat → Int) (cell1 cell2 : Nat) (C B : Nat → Int)
    (bmin bmax : Nat) : Prop where
  win : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ C j ∧ bmin ≤ (C j).toNat ∧ (C j).toNat ≤ bmax
  out : ∀ j, ¬ (cell1 ≤ j ∧ j ≤ cell2) → C j = count j
  mult : ∀ v, bmin ≤ v → v ≤ bmax → B v = N C cell1 cell2 v

theorem members_ok (P : Par) (ws : Nat → BitVec 64) (sp : Spl) (lab count bucket : Nat → Int)
    (cell1 cell2 : Nat) (hc : cell1 < cell2) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (h : members P ws sp lab cell1 (cell2 + 1 - cell1) cell1 count bucket 0 0 = some r) :
    MemOK P.n count cell1 cell2 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  obtain ⟨k, hk⟩ : ∃ k, cell2 + 1 - cell1 = k + 1 := ⟨cell2 - cell1, by omega⟩
  rw [hk, members] at h
  generalize hc0v : vcount P ws sp (lab cell1).toNat = c0 at h
  by_cases hbig : c0 > P.n + 1
  · simp [hbig] at h
  rw [ite_eq_right (by omega), ite_eq_left rfl] at h
  -- all later counts are at most `n + 1` (else `none`)
  have hle : ∀ o < k, vcount P ws sp (lab (cell1 + 1 + o)).toNat ≤ P.n + 1 := by
    intro o ho
    have key : ∀ k' i (cn bu : Nat → Int) (b1 b2 : Nat) r', members P ws sp lab cell1 k' i cn bu b1 b2 =
        some r' → ∀ o < k', vcount P ws sp (lab (i + o)).toNat ≤ P.n + 1 := by
      intro k'
      induction k' with
      | zero => intro _ _ _ _ _ _ _ o ho; omega
      | succ k' ih =>
        intro i cn bu b1 b2 r' hm o ho
        rw [members] at hm
        by_cases hb : vcount P ws sp (lab i).toNat > P.n + 1
        · simp [hb] at hm
        rw [ite_eq_right (by omega)] at hm
        rcases o with _ | o
        · simpa using hb
        · rw [show i + (o + 1) = (i + 1) + o by omega]
          by_cases hi : i = cell1
          · rw [ite_eq_left hi] at hm; exact ih _ _ _ _ _ _ hm o (by omega)
          · rw [ite_eq_right hi] at hm; exact ih _ _ _ _ _ _ hm o (by omega)
    exact key k (cell1 + 1) _ _ _ _ r h o ho
  rw [members_rest P ws sp lab cell1 k (cell1 + 1) _ _ c0 c0 (by omega) (Nat.le_refl _) hle] at h
  generalize hLd : (List.range k).map (fun o => vcount P ws sp (lab (cell1 + 1 + o)).toNat) = L
    at h
  obtain ⟨mn1, mn2⟩ := foldl_min_le' L c0
  obtain ⟨mx1, mx2⟩ := le_foldl_max' L c0
  have hmemL : ∀ j, cell1 + 1 ≤ j → j < cell1 + 1 + k → vcount P ws sp (lab j).toNat ∈ L := by
    intro j h1 h2
    rw [← hLd]
    exact List.mem_map.mpr ⟨j - (cell1 + 1), List.mem_range.mpr (by omega), by
      rw [show cell1 + 1 + (j - (cell1 + 1)) = j by omega]⟩
  cases h
  refine ⟨fun j h1 h2 => ?_, fun j hj => ?_, fun v h1 h2 => ?_⟩
  · dsimp only
    by_cases hj : cell1 + 1 ≤ j ∧ j < cell1 + 1 + k
    · rw [ite_eq_left hj, Int.toNat_natCast]
      have := hmemL j hj.1 hj.2
      exact ⟨by omega, mn2 _ this, mx2 _ this⟩
    · rw [ite_eq_right hj]
      have : j = cell1 := by omega
      subst this
      simp only [upd, ite_true, Int.toNat_natCast]
      exact ⟨by omega, mn1, mx1⟩
  · dsimp only
    rw [ite_eq_right (by omega)]
    simp only [upd]
    rw [ite_eq_right (by omega)]
  · dsimp only
    rw [ite_eq_left ⟨h1, h2⟩]
    unfold N
    rw [hk, occ_mult, mult_succ]
    have hC0 : ((fun j => if cell1 + 1 ≤ j ∧ j < cell1 + 1 + k then
        (vcount P ws sp (lab j).toNat : Int) else upd count cell1 (c0 : Int) j) cell1).toNat = c0 := by
      simp only [upd]; rw [ite_eq_right (by omega)]; simp
    rw [hC0]
    simp only [upd, Int.natCast_add]
    by_cases hv : v = c0
    · subst hv; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [Ne.symm hv]

end Track3.Refine.Nc
