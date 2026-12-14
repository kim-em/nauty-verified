import Track4.Sp.Fn.Cheapautom

/-!
# `t3s_cheapautom`: the model's loop in the routine's counts

The routine keeps `K = #{i' < i : ptn[i'] > level}` and `J = K − nnt`; `cheapautom.go` keeps
`k = K + (n − i)` and `nnt = K − J` at every cell start `i`.

* `go_mono`: both counts only grow along `go` (`K ≤ k'`, `J + nnt' ≤ k'` for the result).
* `res_fin`: at `i = n` the result is `J ≤ 1 ∨ K ≤ 4`.
* `res_false`: inside a nontrivial cell, once `K ≥ 5` and `J ≥ 2` (counted up to a position
  before the cell's end) the result is false.
-/

namespace Track3.SpCheapautom

open Track4.Sp.Fn (cheapRes)
open Track4.Sp.Fn.Cheap (go_ge go_le go_gt)
open Hex.GraphIso.Nauty (cellEnd)

theorem go_mono {ptn : Array Nat} {level n : Nat} (hsz : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) :
    ∀ (f i K J : Nat), i ≤ n → J ≤ K →
      K ≤ (Hex.GraphIso.Nauty.cheapautom.go ptn level f i (K + (n - i)) (K - J)).1 ∧
      J + (Hex.GraphIso.Nauty.cheapautom.go ptn level f i (K + (n - i)) (K - J)).2 ≤
        (Hex.GraphIso.Nauty.cheapautom.go ptn level f i (K + (n - i)) (K - J)).1 := by
  intro f
  induction f with
  | zero =>
    intro i K J _ hJ
    simp only [Hex.GraphIso.Nauty.cheapautom.go]
    omega
  | succ f ih =>
    intro i K J hi hJ
    by_cases hin : i < n
    · by_cases hle : ptn[i]! ≤ level
      · rw [go_le (by omega) hle, show K + (n - i) - 1 = K + (n - (i + 1)) by omega]
        exact ih (i + 1) K J (by omega) hJ
      · have hgt : level < ptn[i]! := by omega
        have hi1 : i + 1 < n := by
          rcases Nat.lt_or_ge (i + 1) n with h | h
          · exact h
          · have : i = n - 1 := by omega
            subst this; omega
        rw [go_gt (by omega) hgt]
        have hsp := NautyVerified.Spec.cellEnd_spec hsz hi1 hlast
        generalize cellEnd ptn level (i + 1) = e at hsp ⊢
        rw [show K + (n - i) - 1 = (K + (e - i)) + (n - (e + 1)) by omega,
          show K - J + 1 = (K + (e - i)) - (J + (e - i - 1)) by omega]
        have := ih (e + 1) (K + (e - i)) (J + (e - i - 1)) (by omega) (by omega)
        omega
    · rw [go_ge (by omega)]
      simp only
      omega

theorem res_fin (K J : Nat) (hJ : J ≤ K) :
    cheapRes (K, K - J) = decide (J ≤ 1 ∨ K ≤ 4) := by
  simp only [cheapRes, decide_eq_decide]
  omega

/-- The early exit: the cell starting at `i` (with `ptn[i] > level`) reaches past `c`, and the
counts up to `c` are `K + (c − i) + 1 ≥ 5` and `J + (c − i) ≥ 2`. -/
theorem res_false {ptn : Array Nat} {level n : Nat} (hsz : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) (f i K J c : Nat) (hi : i < n) (hJ : J ≤ K)
    (hgt : level < ptn[i]!) (hc : c + 1 < cellEnd ptn level (i + 1) + 1) (hic : i ≤ c)
    (hK5 : 5 ≤ K + (c - i) + 1) (hJ2 : 2 ≤ J + (c - i)) :
    cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level (f + 1) i (K + (n - i)) (K - J)) =
      false := by
  have hi1 : i + 1 < n := by
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact h
    · have : i = n - 1 := by omega
      subst this; omega
  rw [go_gt (by omega) hgt]
  have hsp := NautyVerified.Spec.cellEnd_spec hsz hi1 hlast
  generalize cellEnd ptn level (i + 1) = e at hsp hc ⊢
  rw [show K + (n - i) - 1 = (K + (e - i)) + (n - (e + 1)) by omega,
    show K - J + 1 = (K + (e - i)) - (J + (e - i - 1)) by omega]
  have := go_mono hsz hlast f (e + 1) (K + (e - i)) (J + (e - i - 1)) (by omega) (by omega)
  generalize Hex.GraphIso.Nauty.cheapautom.go ptn level f (e + 1) (K + (e - i) + (n - (e + 1)))
    (K + (e - i) - (J + (e - i - 1))) = r at this ⊢
  obtain ⟨a, b⟩ := r
  simp only [cheapRes, decide_eq_false_iff_not] at this ⊢
  omega

/-! ## `go`'s steps in the routine's counts -/

theorem go_sing {ptn : Array Nat} {level n : Nat} (hsz : ptn.size = n) (f i K J : Nat)
    (hi : i < n) (hle : ptn[i]! ≤ level) :
    Hex.GraphIso.Nauty.cheapautom.go ptn level (f + 1) i (K + (n - i)) (K - J) =
      Hex.GraphIso.Nauty.cheapautom.go ptn level f (i + 1) (K + (n - (i + 1))) (K - J) := by
  rw [go_le (by omega) hle, show K + (n - i) - 1 = K + (n - (i + 1)) by omega]

theorem go_cell {ptn : Array Nat} {level n : Nat} (hsz : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) (f i K J : Nat) (hi : i < n) (hJ : J ≤ K)
    (hgt : level < ptn[i]!) :
    Hex.GraphIso.Nauty.cheapautom.go ptn level (f + 1) i (K + (n - i)) (K - J) =
      Hex.GraphIso.Nauty.cheapautom.go ptn level f (cellEnd ptn level (i + 1) + 1)
        ((K + (cellEnd ptn level (i + 1) - i)) + (n - (cellEnd ptn level (i + 1) + 1)))
        ((K + (cellEnd ptn level (i + 1) - i)) - (J + (cellEnd ptn level (i + 1) - i - 1))) := by
  have hi1 : i + 1 < n := by
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact h
    · have : i = n - 1 := by omega
      subst this; omega
  rw [go_gt (by omega) hgt]
  have hsp := NautyVerified.Spec.cellEnd_spec hsz hi1 hlast
  generalize cellEnd ptn level (i + 1) = e at hsp ⊢
  rw [show K + (n - i) - 1 = (K + (e - i)) + (n - (e + 1)) by omega,
    show K - J + 1 = (K + (e - i)) - (J + (e - i - 1)) by omega]

theorem go_end {ptn : Array Nat} {level n : Nat} (hsz : ptn.size = n) (f K J : Nat)
    (hJ : J ≤ K) :
    cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level f n (K + (n - n)) (K - J)) =
      decide (J ≤ 1 ∨ K ≤ 4) := by
  rw [go_ge (by omega), Nat.sub_self, Nat.add_zero]
  exact res_fin K J hJ

end Track3.SpCheapautom
