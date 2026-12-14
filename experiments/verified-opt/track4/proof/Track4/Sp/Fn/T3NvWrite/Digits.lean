import Track4.Sp.Fn.T3NvWrite.Arith
import Track4.Sp.Fn.NvWrite

/-!
# `t3s_nv_write`: the digits of `x < 10 ^ 8`

`n = (lsd x).length` is the number of digits; `z = 8 - n` is the number of leading zero bytes of
the digit word `W8 (D x)` (`D_zero`, `D_lead`), and the ASCII word shifted down by `8 z` holds
`digitsOf x` in its first `n` bytes (`ascii_take`).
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

theorem lsd_len_le (x : Nat) (hx : x < 10 ^ 8) : 1 ≤ (lsd x).length ∧ (lsd x).length ≤ 8 := by
  have h1 : 0 < (lsd x).length := by rw [lsd_eq]; simp
  refine ⟨h1, ?_⟩
  obtain ⟨_, h2⟩ := lsd_len x
  rcases h2 with h2 | h2
  · omega
  · apply Nat.le_of_not_lt; intro h3
    have : 10 ^ 8 ≤ 10 ^ ((lsd x).length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- The digit bytes below `z = 8 - n` are zero. -/
theorem D_zero (x : Nat) (j : Nat) (hj : j < 8 - (lsd x).length) : D x j = 0 := by
  obtain ⟨h1, _⟩ := lsd_len x
  have : 10 ^ (lsd x).length ≤ 10 ^ (7 - j) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold D
  rw [Nat.div_eq_of_lt (by omega)]

/-- Byte `z = 8 - n` is the leading digit, nonzero when `n ≥ 2`. -/
theorem D_lead (x : Nat) (hx : x < 10 ^ 8) (hz : 8 - (lsd x).length < 7) :
    D x (8 - (lsd x).length) ≠ 0 := by
  obtain ⟨h1, h2⟩ := lsd_len x
  obtain ⟨h3, h4⟩ := lsd_len_le x hx
  rcases h2 with h2 | h2
  · omega
  · unfold D
    rw [show 7 - (8 - (lsd x).length) = (lsd x).length - 1 by omega]
    have hp : 10 ^ (lsd x).length = 10 ^ ((lsd x).length - 1) * 10 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hpos := Nat.pow_pos (n := (lsd x).length - 1) (show 0 < 10 by decide)
    have q1 : 1 ≤ x / 10 ^ ((lsd x).length - 1) := (Nat.le_div_iff_mul_le hpos).2 (by omega)
    have q2 : x / 10 ^ ((lsd x).length - 1) < 10 := (Nat.div_lt_iff_lt_mul hpos).2 (by
      rw [Nat.mul_comm]; omega)
    omega

theorem D_lt (x j : Nat) : D x j < 10 := Nat.mod_lt _ (by decide)

theorem toNat_bytes (A i : Nat) :
    (((A : Int) / 256 ^ i) % 256).toNat = A / 256 ^ i % 256 := by
  rw [show ((256 : Int) ^ i) = ((256 ^ i : Nat) : Int) by simp, ← Int.natCast_ediv,
    show ((256 : Int)) = ((256 : Nat) : Int) by rfl, ← Int.natCast_emod, Int.toNat_natCast]

theorem pow_8_256 (a b : Nat) : 2 ^ (8 * a) * 256 ^ b = 256 ^ (a + b) := by
  rw [Nat.pow_mul, Nat.pow_add]

/-- The ASCII word, shifted down by `8 z`, holds `digitsOf x` in its first `n` bytes. -/
theorem ascii_take (x : Nat) (hx : x < 10 ^ 8) (a : BitVec 64)
    (ha : a.toNat = W8 (fun j => 48 + D x j) / 2 ^ (8 * (8 - (lsd x).length))) :
    (Int.toBytes 8 a.toInt).take (lsd x).length = digitsOf x := by
  obtain ⟨hn1, hn8⟩ := lsd_len_le x hx
  have hW := W8_lt (fun j => 48 + D x j) (fun j _ => by have := D_lt x j; omega)
  have hlt : a.toNat < 2 ^ 63 := by rw [ha]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hW
  have hint : a.toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [show 2 * a.toNat < 2 ^ 64 by omega, ↓reduceIte]
  rw [hint, ← lsd_reverse]
  apply List.ext_getElem
  · simp [Int.toBytes_length]; omega
  intro i h1 h2
  simp only [List.length_take, Int.toBytes_length] at h1
  rw [List.getElem_take, toBytes_getElem 8 _ i (by omega), toNat_bytes, List.getElem_reverse]
  obtain ⟨_, hs⟩ := lsd_spec ((lsd x).length - 1) x (by
    rw [show (lsd x).length - 1 + 1 = (lsd x).length by omega]; exact (lsd_len x).1) (by
    rcases (lsd_len x).2 with h | h
    · left; omega
    · right; exact h)
  have := hs ((lsd x).length - 1 - i) (by omega)
  rw [getElem!_pos _ _ (by omega)] at this
  rw [this, ha, Nat.div_div_eq_div_mul, pow_8_256,
    W8_byte _ (fun j _ => by have := D_lt x j; omega) _ (by omega)]
  unfold D
  rw [show 7 - (8 - (lsd x).length + i) = (lsd x).length - 1 - i by omega]

theorem W8_or60 (x : Nat) : W8 (D x) ||| 1152921504606846976 = W8 (D x) + 1152921504606846976 := by
  have hW60 := W8_lt60 _ (fun j _ => D_lt x j)
  rw [Nat.or_comm, show (1152921504606846976 : Nat) = 2 ^ 60 * 1 by decide,
    ← Nat.two_pow_add_eq_or_of_lt hW60]
  omega

/-- The lowest set bit of `y = W8 (D x) + 2 ^ 60` is in byte `z = 8 - n`. -/
theorem lowbit_fact (x : Nat) (hx : x < 10 ^ 8) : ∃ k, k < 64 ∧ k / 8 = 8 - (lsd x).length ∧
    BitVec.ofNat 64 (W8 (D x) + 1152921504606846976) &&& -BitVec.ofNat 64 (W8 (D x) + 1152921504606846976) =
      1#64 <<< k := by
  have hd : ∀ j < 8, D x j < 10 := fun j _ => D_lt x j
  obtain ⟨hn1, hn8⟩ := lsd_len_le x hx
  have hlow := W8_low (D x) hd (8 - (lsd x).length) (by omega) (fun j hj => D_zero x j hj)
    (fun hz => D_lead x hx hz)
  obtain ⟨k, hk8, hk1, hk2⟩ := low_bit_nat _ _ hlow.1 hlow.2
  have hk64 : k < 64 := by omega
  refine ⟨k, hk64, hk8, ?_⟩
  refine bv_lowbit _ k hk64 ?_ ?_
  · rw [BitVec.getLsbD_ofNat]; simp only [hk64, decide_true, Bool.true_and]; exact hk1
  · intro j hj; rw [BitVec.getLsbD_ofNat]; simp only [Bool.and_eq_false_iff]; right; exact hk2 j hj

theorem shl_ne (k : Nat) (hk : k < 64) : (1#64 <<< k == (0 : BitVec 64)) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg (fun y => y.getLsbD k) h
  simp [BitVec.getLsbD_shiftLeft, hk] at this

theorem bsr_pow' (k : Nat) (hk : k < 64) :
    (BitVec.ofNat 64 63 - (1#64 <<< k).clz) &&& 56#64 = BitVec.ofNat 64 (8 * (k / 8)) :=
  bsr_pow ⟨k, hk⟩

end Track3.SpNvWrite
