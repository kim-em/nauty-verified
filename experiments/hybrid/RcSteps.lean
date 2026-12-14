import RcPick

/-!
# The model's scans in closed form

The asm's scans stop at the first index with their property; so do the model's: `split2`
(`RefineCells.cellEnd`, `cellEnd_eq`, `cellEnd_lt`), `wlo` (`RefineCore.lowNZ`, `lowNZ_eq`) and
`wn` (`RefineCore.highNZ`, `highNZ_eq`). `addLabs` adds its last label last (`addLabs_snoc`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.RefineCells (cellEnd addElt)
open NautyVerified.RefineCore (lowNZ highNZ addLabs)

theorem cellEnd_eq (ptn : Nat → Int) (level : Int) :
    ∀ (k j e : Nat), j ≤ e → e < j + k → (∀ i, j ≤ i → i < e → level < ptn i) → ptn e ≤ level →
      cellEnd ptn level k j = e := by
  intro k
  induction k with
  | zero => intro j e _ h; omega
  | succ k ih =>
    intro j e h1 h2 hlt he
    rw [cellEnd]
    by_cases hj : j = e
    · subst hj; rw [if_neg (by omega)]
    · rw [if_pos (hlt j (Nat.le_refl _) (by omega))]
      exact ih (j + 1) e (by omega) (by omega) (fun i i1 i2 => hlt i (by omega) i2) he

/-- A `cellEnd` that stops before its fuel runs out stops at an entry `≤ level`. -/
theorem cellEnd_lt (ptn : Nat → Int) (level : Int) :
    ∀ (k j : Nat), cellEnd ptn level k j < j + k →
      j ≤ cellEnd ptn level k j ∧ ptn (cellEnd ptn level k j) ≤ level ∧
        ∀ i, j ≤ i → i < cellEnd ptn level k j → level < ptn i := by
  intro k
  induction k with
  | zero => intro j h; rw [cellEnd] at h; omega
  | succ k ih =>
    intro j h
    rw [cellEnd] at h ⊢
    by_cases hp : ptn j > level
    · rw [if_pos hp] at h ⊢
      obtain ⟨a, b, c⟩ := ih (j + 1) (by omega)
      refine ⟨by omega, b, fun i i1 i2 => ?_⟩
      by_cases hij : i = j
      · subst hij; exact hp
      · exact c i (by omega) i2
    · rw [if_neg hp] at h ⊢
      exact ⟨Nat.le_refl _, by omega, fun i i1 i2 => by omega⟩

theorem lowNZ_eq (ws : Nat → BitVec 64) :
    ∀ (f k a : Nat), k ≤ a → a < k + f → (∀ i, k ≤ i → i < a → ws i = 0) → ws a ≠ 0 → lowNZ ws f k = a := by
  intro f
  induction f with
  | zero => intro k a _ h; omega
  | succ f ih =>
    intro k a h1 h2 hz ha
    rw [lowNZ]
    by_cases hk : k = a
    · subst hk; rw [if_neg ha]
    · rw [if_pos (hz k (Nat.le_refl _) (by omega))]
      exact ih (k + 1) a (by omega) (by omega) (fun i i1 i2 => hz i (by omega) i2) ha

theorem highNZ_eq (ws : Nat → BitVec 64) :
    ∀ (f k K : Nat), 1 ≤ K → K ≤ k → k - K < f → (∀ i, K ≤ i → i < k → ws i = 0) → ws (K - 1) ≠ 0 →
      highNZ ws f k = K := by
  intro f
  induction f with
  | zero => intro k K _ _ h; omega
  | succ f ih =>
    intro k K h0 h1 h2 hz hK
    rw [highNZ]
    by_cases hk : k = K
    · subst hk; rw [if_neg hK]
    · rw [if_pos (hz (k - 1) (by omega) (by omega))]
      exact ih (k - 1) K h0 (by omega) (by omega) (fun i i1 i2 => hz i i1 (by omega)) hK

theorem addLabs_snoc (lab : Nat → Int) :
    ∀ (k i : Nat) (ws : Nat → BitVec 64),
      addLabs lab (k + 1) i ws = addElt (addLabs lab k i ws) (lab (i + k)).toNat := by
  intro k
  induction k with
  | zero => intro i ws; rfl
  | succ k ih =>
    intro i ws
    rw [addLabs, ih (i + 1), show i + 1 + k = i + (k + 1) by omega]
    rfl

end NautyVerified.Hybrid.RcAsm
