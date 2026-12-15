import NautyVerified.Proofs.CheapautomLeaf.Model
import NautyVerified.Proofs.Cheapautom.Loop

/-!
# The model computes HexGraphIso's `cheapautom`

`result_hex`: on the inputs of a dispatch call (`digraph = FALSE`, `ptn` an array of `n`
naturals below `2^31` whose last cell is closed), the model's result is HexGraphIso's
`cheapautom ptn level n` as `1` or `0`.

The scan walks indices, HexGraphIso's `cheapautom.go` whole cells (`cellEnd`). At a cell
boundary `c` the scan's `ex` is `k + c - n` for HexGraphIso's count `k` (`walk` runs a
nontrivial cell to its end). The scan's early exit fires only when the C's final test must fail:
`ex` and `ex - nnt` never decrease (`Cheapautom.go_gap`), so a test that holds at a cell's end
holds at the final count (`scan_go`). This is the lemma that the C's final test always holds
when the loop completes.
-/

namespace NautyVerified.CheapautomLeaf

open Hex.GraphIso.Nauty (cellEnd)
open NautyVerified.Proofs.Cheapautom (go_succ_lt go_ge go_gap)

/-- The exit test on `ex` and `nnt`: `ex > nnt + 1 && ex > 4`. -/
abbrev T (ex nnt : Nat) : Prop := nnt + 1 < ex ∧ 4 < ex

/-- The model's inputs of an array. -/
def ofArray (ptn : Array Nat) (level n : Nat) : Par :=
  { n := n, level := level, digraph := 0, ptn := fun i => (ptn[i]! : Int) }

/-- A nontrivial cell, from `j` (with `cur = j - c`) to its end `e`. -/
theorem walk (P : Par) (n c e ex nnt : Nat) (he : e < n) :
    ∀ d j, j + d = e → c ≤ j → (∀ i, j ≤ i → i < e → P.level < P.ptn i) →
      scan P (n - j) j ex nnt (j - c) = scan P (n - e) e ex nnt (e - c)
  | 0, j, hj, _, _ => by rw [show j = e by omega]
  | d + 1, j, hj, hcj, hlt => by
    rw [show n - j = (n - (j + 1)) + 1 by omega, scan, if_pos (hlt j (Nat.le_refl _) (by omega)),
      show j - c + 1 = j + 1 - c by omega]
    exact walk P n c e ex nnt he d (j + 1) (by omega) (by omega) fun i h1 h2 => hlt i (by omega) h2

theorem scan_go (ptn : Array Nat) (level n : Nat) (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) :
    ∀ F c ex k nnt, c ≤ n → ex + n = k + c → n - c ≤ F → ¬ T ex nnt →
      scan (ofArray ptn level n) (n - c) c ex nnt 0 =
        decide (¬ T (Hex.GraphIso.Nauty.cheapautom.go ptn level F c k nnt).1
          (Hex.GraphIso.Nauty.cheapautom.go ptn level F c k nnt).2) := by
  intro F
  induction F with
  | zero =>
    intro c ex k nnt hc hk hF hT
    have hcn : c = n := by omega
    subst hcn
    rw [go_ge ptn level _ _ _ _ (by rw [hs]; omega), Nat.sub_self, scan]
    simp only
    rw [show ex = k by omega] at hT
    simp [hT]
  | succ F ih =>
    intro c ex k nnt hc hk hF hT
    by_cases hcn : c < n
    · rw [go_succ_lt ptn level _ _ _ _ (by rw [hs]; omega)]
      by_cases hgt : ptn[c]! > level
      · rw [if_pos hgt]
        have hc1 : c + 1 < n := by
          rcases Nat.lt_or_ge (c + 1) n with h1 | h1
          · exact h1
          · have : c = n - 1 := by omega
            subst this; omega
        have hsp := NautyVerified.Spec.cellEnd_spec hs hc1 hlast
        obtain ⟨e, he⟩ : ∃ e, e = cellEnd ptn level (c + 1) := ⟨_, rfl⟩
        rw [← he] at hsp ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hsp
        have hw := walk (ofArray ptn level n) n c e ex nnt h2 (e - c) c (by omega) (Nat.le_refl _)
          fun i hi1 hi2 => by
            show ((level : Nat) : Int) < ((ptn[i]! : Nat) : Int)
            rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
            · exact_mod_cast hgt
            · exact_mod_cast h4 i (by omega) hi2
        rw [Nat.sub_self] at hw
        rw [hw, show n - e = (n - (e + 1)) + 1 by omega, scan]
        have hne : ¬ ((ofArray ptn level n).level < (ofArray ptn level n).ptn e) := by
          show ¬ ((level : Nat) : Int) < ((ptn[e]! : Nat) : Int)
          omega
        rw [if_neg hne, if_neg (by omega)]
        have hk1 : 1 ≤ k := by omega
        by_cases hT' : nnt + 2 < ex + (e - c) ∧ 4 < ex + (e - c)
        · rw [if_pos hT']
          have hg := go_gap ptn level (by rw [hs]; exact hlast) F (e + 1) (k - 1) (nnt + 1)
            (by omega) (by omega)
          simp only [T, Bool.false_eq, decide_eq_false_iff_not, Classical.not_not]
          rw [hs] at hg
          omega
        · rw [if_neg hT']
          exact ih (e + 1) (ex + (e - c)) (k - 1) (nnt + 1) (by omega) (by omega) (by omega)
            (by simp only [T]; omega)
      · rw [if_neg hgt, show n - c = (n - (c + 1)) + 1 by omega, scan]
        have hne : ¬ ((ofArray ptn level n).level < (ofArray ptn level n).ptn c) := by
          show ¬ ((level : Nat) : Int) < ((ptn[c]! : Nat) : Int)
          omega
        rw [if_neg hne, if_pos rfl]
        exact ih (c + 1) ex (k - 1) nnt (by omega) (by omega) (by omega) hT
    · have hcn' : c = n := by omega
      subst hcn'
      rw [go_ge ptn level _ _ _ _ (by rw [hs]; omega), Nat.sub_self, scan]
      rw [show ex = k by omega] at hT
      simp [hT]

/-- **The model is HexGraphIso's `cheapautom`** on the inputs of a dispatch call. -/
theorem result_hex (ptn : Array Nat) (level n : Nat) (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) :
    result (ofArray ptn level n) = if Hex.GraphIso.Nauty.cheapautom ptn level n then 1 else 0 := by
  obtain ⟨K, NN, hR⟩ : ∃ K NN, Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 n 0 = (K, NN) :=
    ⟨_, _, rfl⟩
  have hRes : Hex.GraphIso.Nauty.cheapautom ptn level n = decide (K ≤ NN + 1 ∨ K ≤ 4) := by
    simp only [Hex.GraphIso.Nauty.cheapautom, hR]
  have hsc := scan_go ptn level n hs hlast n 0 0 n 0 (by omega) (by omega) (by omega)
    (by simp [T])
  rw [hR, Nat.sub_zero] at hsc
  have hres : result (ofArray ptn level n) =
      if n = 0 then 1 else if scan (ofArray ptn level n) n 0 0 0 0 then 1 else 0 := rfl
  rw [hres]
  by_cases hn : n = 0
  · subst hn
    have : Hex.GraphIso.Nauty.cheapautom.go ptn level 0 0 0 0 = (0, 0) := rfl
    rw [this] at hR
    cases hR
    simp [hRes]
  · simp only [hn, ↓reduceIte, hsc, hRes]
    by_cases h : K ≤ NN + 1 ∨ K ≤ 4
    · have : ¬ T K NN := by simp only [T]; omega
      simp [this, h]
    · have : T K NN := by simp only [T]; omega
      simp [this, h]

/-- The model's domain holds on the inputs of a dispatch call. -/
theorem dom_ofArray (ptn : Array Nat) (level n : Nat) (hsm : ∀ x < n, ptn[x]! < 2147483648)
    (hlast : ptn[n - 1]! ≤ level) (hn : n < 2147483648) (hlev : level < 2147483648) :
    Dom (ofArray ptn level n) where
  n_lt := hn
  level_ge := by show -2 ^ 31 ≤ ((level : Nat) : Int); omega
  level_lt := by show ((level : Nat) : Int) < 2 ^ 31; omega
  ptn_ge i _ := by show -2 ^ 31 ≤ ((ptn[i]! : Nat) : Int); omega
  ptn_lt i hi := by show ((ptn[i]! : Nat) : Int) < 2 ^ 31; have := hsm i hi; omega
  last _ _ := by show ((ptn[n - 1]! : Nat) : Int) ≤ ((level : Nat) : Int); omega

end NautyVerified.CheapautomLeaf
