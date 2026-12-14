import NautyVerified.Proofs.RefineCore.Pick

/-!
# The splitter's set and its window

`workset_sim`: the model's `workset` for the splitter `[split1, split2]` (`EMPTYSET` and
`ADDELEMENT` of the splitter's labels), cut to `m` words, represents HexGraphIso's
`worksetOf`; its window `wlo = lowNZ`, `wn = highNZ - wlo` is nonempty, within the `m`
words, and holds every nonzero word.
-/

namespace NautyVerified.RefineCore

open NautyVerified.Spec Hex.GraphIso.Nauty
open NautyVerified.RefineCells (addElt setRep_addElt)

/-- The set of the first `k` labels from `lo`. -/
def wsK {n : Nat} (lab : Array Nat) (lo k : Nat) : VSet n :=
  (List.range k).foldl (fun w o => w.insert lab[lo + o]!) .empty

theorem wsK_succ {n : Nat} (lab : Array Nat) (lo k : Nat) :
    (wsK lab lo (k + 1) : VSet n) = (wsK lab lo k : VSet n).insert lab[lo + k]! := by
  simp [wsK, List.range_succ]

theorem wsK_mem {n : Nat} (lab : Array Nat) (lo : Nat) (hl : lab[lo]! < n) :
    ∀ k, 0 < k → (wsK lab lo k : VSet n).mem lab[lo]! = true
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by rw [wsK_succ, Nat.add_zero]; exact VSet.mem_insert_self _ hl
  | k + 2, _ => by
    rw [wsK_succ]; exact VSet.mem_insert_mono _ _ (wsK_mem lab lo hl (k + 1) (by omega))

theorem setRep_ext {n M : Nat} {a b : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s)
    (he : ∀ k < M, b k = a k) : SetRep b M s :=
  ⟨h.1, fun v hv => by rw [← h.2 v hv]; simp only [SetwordsMem, he _ (show v / 64 < M by omega)]⟩

theorem addLabs_sim {n M : Nat} {f : Nat → Int} {lab : Array Nat} (lo : Nat)
    (hf : ∀ i < n, f i = (lab[i]! : Int)) (hok : ∀ i < n, lab[i]! < n) :
    ∀ (k j : Nat) (a : Nat → BitVec 64), lo + j + k ≤ n →
      SetRep a M (wsK lab lo j : VSet n) →
      SetRep (addLabs f k (lo + j) a) M (wsK lab lo (j + k) : VSet n)
  | 0, j, a, _, h => h
  | k + 1, j, a, hk, h => by
    simp only [addLabs]
    have hv : (f (lo + j)).toNat = lab[lo + j]! := by rw [hf _ (by omega)]; simp
    have h1 : SetRep (addElt a (f (lo + j)).toNat) M (wsK lab lo (j + 1) : VSet n) := by
      rw [wsK_succ, hv]; exact setRep_addElt h (hok _ (by omega))
    have := addLabs_sim lo hf hok k (j + 1) _ (by omega) h1
    rwa [show lo + (j + 1) = lo + j + 1 by omega, show j + 1 + k = j + (k + 1) by omega] at this

theorem lowNZ_spec (ws : Nat → BitVec 64) :
    ∀ f k, (∃ j, k ≤ j ∧ j < k + f ∧ ws j ≠ 0) →
      k ≤ lowNZ ws f k ∧ lowNZ ws f k < k + f ∧ ws (lowNZ ws f k) ≠ 0 ∧
        ∀ j, k ≤ j → j < lowNZ ws f k → ws j = 0
  | 0, k, ⟨j, h1, h2, _⟩ => absurd h2 (by omega)
  | f + 1, k, ⟨j, h1, h2, h3⟩ => by
    simp only [lowNZ]
    by_cases hz : ws k = 0
    · rw [ite_eq_left hz]
      have hjk : j ≠ k := fun h => by subst h; exact h3 hz
      obtain ⟨a, b, c, d⟩ := lowNZ_spec ws f (k + 1) ⟨j, by omega, by omega, h3⟩
      refine ⟨by omega, by omega, c, fun i hi1 hi2 => ?_⟩
      by_cases hik : i = k
      · subst hik; exact hz
      · exact d i (by omega) hi2
    · rw [ite_eq_right hz]
      exact ⟨Nat.le_refl _, by omega, hz, fun i h1 h2 => absurd h2 (by omega)⟩

theorem highNZ_spec (ws : Nat → BitVec 64) :
    ∀ f k, k ≤ f → (∃ j < k, ws j ≠ 0) →
      highNZ ws f k ≤ k ∧ 0 < highNZ ws f k ∧ ws (highNZ ws f k - 1) ≠ 0 ∧
        ∀ j, highNZ ws f k ≤ j → j < k → ws j = 0
  | 0, k, hk, ⟨j, h1, _⟩ => absurd h1 (by omega)
  | f + 1, k, hk, ⟨j, h1, h3⟩ => by
    simp only [highNZ]
    by_cases hz : ws (k - 1) = 0
    · rw [ite_eq_left hz]
      have hjk : j ≠ k - 1 := fun h => by subst h; exact h3 hz
      obtain ⟨a, b, c, d⟩ := highNZ_spec ws f (k - 1) (by omega) ⟨j, by omega, h3⟩
      refine ⟨by omega, b, c, fun i hi1 hi2 => ?_⟩
      by_cases hik : i = k - 1
      · subst hik; exact hz
      · exact d i hi1 (by omega)
    · rw [ite_eq_right hz]
      exact ⟨Nat.le_refl _, by omega, hz, fun i h1 h2 => absurd h2 (by omega)⟩

/-- The model's splitter set and window. -/
theorem workset_sim {n M : Nat} {f : Nat → Int} {lab : Array Nat} {w : Nat → BitVec 64}
    {split1 split2 : Nat} (hnM : n ≤ 64 * M)
    (hf : ∀ i < n, f i = (lab[i]! : Int)) (hok : ∀ i < n, lab[i]! < n)
    (h12 : split1 ≤ split2) (h2n : split2 < n) :
    let ws := addLabs f (split2 + 1 - split1) split1 (fun k => if k < M then 0 else w k)
    let wlo := lowNZ ws M 0
    let wn := highNZ ws M M - wlo
    SetRep (cutW M ws) M (worksetOf n lab split1 split2) ∧
      (∀ k < M, (k < wlo ∨ wlo + wn ≤ k) → cutW M ws k = 0) ∧ 0 < wn ∧ wlo + wn ≤ M := by
  intro ws wlo wn
  have h0 : SetRep (fun k => if k < M then (0 : BitVec 64) else w k) M (wsK lab split1 0 : VSet n) :=
    setRep_ext (setRep_empty hnM) fun k hk => by simp [hk]
  have hrep : SetRep ws M (worksetOf n lab split1 split2) := by
    have := addLabs_sim (M := M) split1 hf hok (split2 + 1 - split1) 0 _ (by omega) h0
    simp only [Nat.add_zero, Nat.zero_add] at this
    exact this
  have hmem : (worksetOf n lab split1 split2).mem lab[split1]! = true :=
    wsK_mem lab split1 (hok _ (by omega)) _ (by omega)
  have hv : lab[split1]! < 64 * M := by have := hok split1 (by omega); omega
  have hnz : ws (lab[split1]! / 64) ≠ 0 := fun h => by
    have := hrep.2 _ hv
    rw [hmem] at this
    simp [SetwordsMem, h] at this
  have hjM : lab[split1]! / 64 < M := by omega
  obtain ⟨l1, l2, l3, l4⟩ := lowNZ_spec ws M 0 ⟨_, Nat.zero_le _, by omega, hnz⟩
  obtain ⟨u1, u2, u3, u4⟩ := highNZ_spec ws M M (Nat.le_refl _) ⟨_, hjM, hnz⟩
  have hlu : wlo < highNZ ws M M := by
    have : ¬ highNZ ws M M - 1 < wlo := fun h => u3 (l4 _ (Nat.zero_le _) h)
    show lowNZ ws M 0 < highNZ ws M M
    omega
  refine ⟨setRep_cutW hrep, fun k hk hw => ?_, by omega, by omega⟩
  simp only [cutW, ite_eq_left hk]
  rcases hw with hw | hw
  · exact l4 k (Nat.zero_le _) hw
  · exact u4 k (by omega) hk

end NautyVerified.RefineCore
