import Track4.Sp.Fn.T3NvWrite.Arith
import Track4.Sp.Fn.NvWrite

/-!
# `t3s_nv_write`: the digits of `x ≤ 9999`

`n = (lsd x).length` is the number of digits and `zc x = [x < 1000] + [x < 100] + [x < 10]` the
number of leading zero digits of 4 (`len_zc`); the ASCII word `WB x`, shifted down by `8 zc x`,
holds `digitsOf x ++ [10]` in its first `n + 1` bytes (`ascii_take`).
-/

namespace Track3.SpNvWrite

open Track4.Sp.Fn (lsd lsd_eq lsd_reverse toBytes_getElem)
open Track4.Sp.Fn (digitsOf)


/-- The digits of `x < 10 ^ (n + 1)` with `n + 1` digits. -/
theorem lsd_spec : ∀ n x, x < 10 ^ (n + 1) → (n = 0 ∨ 10 ^ n ≤ x) →
    (lsd x).length = n + 1 ∧ ∀ i, i < n + 1 → (lsd x)[i]! = (48 + x / 10 ^ i % 10).toUInt8 := by
  intro n
  induction n with
  | zero =>
    intro x hx _
    rw [lsd_eq]; simp only [show x < 10 by omega, ↓reduceIte]
    refine ⟨rfl, fun i hi => ?_⟩
    rw [show i = 0 by omega]; simp
  | succ n ih =>
    intro x hx hn
    have h10 : 10 ≤ x := by
      rcases hn with h | h
      · omega
      · have : 10 ≤ 10 ^ (n + 1) := by
          rw [Nat.pow_succ]; have := Nat.pow_pos (n := n) (show 0 < 10 by decide); omega
        omega
    have hx' : x / 10 < 10 ^ (n + 1) := by rw [Nat.pow_succ] at hx; omega
    have hn' : n = 0 ∨ 10 ^ n ≤ x / 10 := by
      rcases hn with h | h
      · omega
      · right; rw [Nat.pow_succ] at h; omega
    obtain ⟨ih1, ih2⟩ := ih (x / 10) hx' hn'
    rw [lsd_eq]; simp only [show ¬ x < 10 by omega, ↓reduceIte, List.length_cons, ih1]
    refine ⟨trivial, fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem!_cons_succ, ih2 i (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ,
        Nat.mul_comm (10 ^ i) 10]

/-- `x` has `(lsd x).length` digits. -/
theorem lsd_len (x : Nat) :
    x < 10 ^ (lsd x).length ∧ ((lsd x).length = 1 ∨ 10 ^ ((lsd x).length - 1) ≤ x) := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
  rw [lsd_eq]
  by_cases h : x < 10
  · simp [h]
  · simp only [h, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
    obtain ⟨h1, h2⟩ := ih (x / 10) (by omega)
    refine ⟨by rw [Nat.pow_succ]; omega, Or.inr ?_⟩
    rcases h2 with h2 | h2
    · rw [h2]; omega
    · have : (lsd (x / 10)).length = (lsd (x / 10)).length - 1 + 1 := by
        have : 0 < (lsd (x / 10)).length := by rw [lsd_eq]; simp
        omega
      rw [this, Nat.pow_succ]; omega


/-- The leading zero digits of `x` among 4. -/
def zc (x : Nat) : Nat := (if x < 1000 then 1 else 0) + (if x < 100 then 1 else 0) + (if x < 10 then 1 else 0)

theorem len_zc (x : Nat) (hx : x ≤ 9999) : (lsd x).length + zc x = 4 := by
  unfold zc
  by_cases h3 : 1000 ≤ x
  · rw [(lsd_spec 3 x (by omega) (Or.inr (by omega))).1]; simp only [show ¬ x < 1000 by omega,
      show ¬ x < 100 by omega, show ¬ x < 10 by omega, ↓reduceIte]
  by_cases h2 : 100 ≤ x
  · rw [(lsd_spec 2 x (by omega) (Or.inr (by omega))).1]; simp only [show x < 1000 by omega,
      show ¬ x < 100 by omega, show ¬ x < 10 by omega, ↓reduceIte]
  by_cases h1 : 10 ≤ x
  · rw [(lsd_spec 1 x (by omega) (Or.inr (by omega))).1]; simp only [show x < 1000 by omega,
      show x < 100 by omega, show ¬ x < 10 by omega, ↓reduceIte]
  · rw [(lsd_spec 0 x (by omega) (Or.inl rfl)).1]; simp only [show x < 1000 by omega,
      show x < 100 by omega, show x < 10 by omega, ↓reduceIte]

theorem toNat_bytes (A i : Nat) :
    (((A : Int) / 256 ^ i) % 256).toNat = A / 256 ^ i % 256 := by
  rw [show ((256 : Int) ^ i) = ((256 ^ i : Nat) : Int) by simp, ← Int.natCast_ediv,
    show ((256 : Int)) = ((256 : Nat) : Int) by rfl, ← Int.natCast_emod, Int.toNat_natCast]

theorem pow_8_256 (a b : Nat) : 2 ^ (8 * a) * 256 ^ b = 256 ^ (a + b) := by
  rw [Nat.pow_mul, Nat.pow_add]

/-- The ASCII word, shifted down by `8 zc x`, holds `digitsOf x ++ [10]` in its first `n + 1`
bytes. -/
theorem ascii_take (x : Nat) (hx : x ≤ 9999) (a : BitVec 64)
    (ha : a.toNat = WB x / 2 ^ (8 * zc x)) :
    (Int.toBytes 8 a.toInt).take ((lsd x).length + 1) = digitsOf x ++ [10] := by
  have hz := len_zc x hx
  have hW := WB_lt x
  have hlt : a.toNat < 2 ^ 63 := by rw [ha]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hint : a.toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [show 2 * a.toNat < 2 ^ 64 by omega, ↓reduceIte]
  rw [hint, ← lsd_reverse]
  apply List.ext_getElem
  · simp [Int.toBytes_length]; omega
  intro i h1 h2
  simp only [List.length_take, Int.toBytes_length] at h1
  rw [List.getElem_take, toBytes_getElem 8 _ i (by omega), toNat_bytes, ha, Nat.div_div_eq_div_mul,
    pow_8_256, WB_byte x hx _ (by omega)]
  by_cases hi : i < (lsd x).length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
    obtain ⟨_, hs⟩ := lsd_spec ((lsd x).length - 1) x (by
      rw [show (lsd x).length - 1 + 1 = (lsd x).length by omega]; exact (lsd_len x).1) (by
      rcases (lsd_len x).2 with h | h
      · left; omega
      · right; exact h)
    have := hs ((lsd x).length - 1 - i) (by omega)
    rw [getElem!_pos _ _ (by omega)] at this
    rw [this, if_neg (by omega), show 3 - (zc x + i) = (lsd x).length - 1 - i by omega]
  · rw [List.getElem_append_right (by simp; omega), if_pos (by omega)]
    simp only [List.length_reverse, show i - (lsd x).length = 0 by omega, List.getElem_singleton]
    rfl

end Track3.SpNvWrite
