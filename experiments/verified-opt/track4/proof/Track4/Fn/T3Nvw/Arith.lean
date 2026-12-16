import Track4.Fn.T3NvWrite.Arith

/-!
# `t3_nvw`: the digit arithmetic (pure, on `Nat`)

Every lemma holds for every input in the stated range (no testing, no enumeration over more than
a few cases):
* `div1e8`: `u * M / 2 ^ 90 = u / 10 ^ 8` for every `u < 2 ^ 64` (`M = 0xabcc77118461cefd`, the
  `mulq`/`shrq $26` pair);
* the 8-digit SWAR chain for `x < 10 ^ 8` (`s_hi`, `s_or`, `s_h`, `s_m`, `s_t`, `s_y`): the word
  `SW x` has the decimal digit `x / 10 ^ (7 - i) % 10` in byte `i`;
* `lowbit`: `y &&& -y = 2 ^ j` for `y = 2 ^ j * o`, `o` odd (the `negq`/`andq` pair).
-/

namespace Track3.Nvw

open Track3.NvWrite (lane_and)

/-! ## Division by `10 ^ 8` -/

theorem div1e8 (u : Nat) (hu : u < 2 ^ 64) :
    u * 12379400392853802749 / 2 ^ 90 = u / 100000000 := by
  apply Nat.div_eq_of_lt_le <;> omega

/-! ## The SWAR chain -/

theorem s_hi (x : Nat) (hx : x < 100000000) : x * 109951163 / 2 ^ 40 = x / 10000 := by
  apply Nat.div_eq_of_lt_le <;> omega

theorem or_lane (j a b : Nat) (ha : a < 2 ^ j) : (2 ^ j * b) ||| a = 2 ^ j * b + a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul]
  by_cases h : i < j
  · simp [h]; intro h'; omega
  · have : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, this]; omega

theorem s_or (lo hi : Nat) (hlo : lo < 10000) (hhi : hi < 10000) :
    (2 ^ 32 * lo % 2 ^ 64) ||| hi = 2 ^ 32 * lo + hi := by
  rw [Nat.mod_eq_of_lt (by omega), or_lane 32 _ _ (by omega)]

theorem lane32 (H l : Nat) (hl : l < 2 ^ 32) :
    (2 ^ 32 * H + l) / 2 ^ 20 &&& 545460846719 = 2 ^ 32 * (H / 2 ^ 20 % 128) + l / 2 ^ 20 % 128 := by
  have e : (2 ^ 32 * H + l) / 2 ^ 20 = 2 ^ 32 * (H / 2 ^ 20) + (2 ^ 12 * (H % 2 ^ 20) + l / 2 ^ 20) := by
    omega
  rw [e, show (545460846719 : Nat) = 2 ^ 32 * (2 ^ 7 - 1) + (2 ^ 7 - 1) by decide,
    lane_and _ _ _ _ _ (by omega) (by decide), Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem d100 (x : Nat) (hx : x < 10000) : x * 10486 / 2 ^ 20 = x / 100 := by
  apply Nat.div_eq_of_lt_le <;> omega

theorem d10 (x : Nat) (hx : x < 100) : x * 103 / 2 ^ 10 = x / 10 := by
  apply Nat.div_eq_of_lt_le <;> omega

theorem s_h (lo hi : Nat) (hlo : lo < 10000) (hhi : hi < 10000) :
    (2 ^ 32 * lo + hi) * 10486 / 2 ^ 20 &&& 545460846719 = 2 ^ 32 * (lo / 100) + hi / 100 := by
  rw [show (2 ^ 32 * lo + hi) * 10486 = 2 ^ 32 * (lo * 10486) + hi * 10486 by omega,
    lane32 _ _ (by omega), d100 lo hlo, d100 hi hhi]
  omega

theorem s_m (lo hi : Nat) (hlo : lo < 10000) (hhi : hi < 10000) :
    (2 ^ 16 * (2 ^ 32 * lo + hi) + (2 ^ 32 * (lo / 100) + hi / 100) * 18446744073702998017) % 2 ^ 64 =
      2 ^ 48 * (lo % 100) + 2 ^ 32 * (lo / 100) + 2 ^ 16 * (hi % 100) + hi / 100 := by
  omega

theorem lane16 (H l K : Nat) (hl : l < 2 ^ 14) :
    (2 ^ 16 * H + l) / 2 ^ 10 &&& (2 ^ 16 * K + 15) = 2 ^ 16 * (H / 2 ^ 10 &&& K) + l / 2 ^ 10 := by
  have e : (2 ^ 16 * H + l) / 2 ^ 10 = 2 ^ 16 * (H / 2 ^ 10) + (2 ^ 6 * (H % 2 ^ 10) + l / 2 ^ 10) := by
    omega
  rw [e, show (15 : Nat) = 2 ^ 4 - 1 by decide, lane_and _ _ _ _ _ (by omega) (by decide),
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem s_t (a b c d : Nat) (ha : a < 100) (hb : b < 100) (hc : c < 100) (hd : d < 100) :
    (2 ^ 48 * d + 2 ^ 32 * c + 2 ^ 16 * b + a) * 103 / 2 ^ 10 &&& 4222189076152335 =
      2 ^ 48 * (d / 10) + 2 ^ 32 * (c / 10) + 2 ^ 16 * (b / 10) + a / 10 := by
  have e1 : (2 ^ 48 * d + 2 ^ 32 * c + 2 ^ 16 * b + a) * 103 =
      2 ^ 16 * (2 ^ 16 * (2 ^ 16 * (d * 103) + c * 103) + b * 103) + a * 103 := by omega
  rw [e1, show (4222189076152335 : Nat) = 2 ^ 16 * (2 ^ 16 * (2 ^ 16 * 15 + 15) + 15) + 15 by decide,
    lane16 _ _ _ (by omega)]
  have e2 : (2 ^ 16 * (2 ^ 16 * (d * 103) + c * 103) + b * 103) / 2 ^ 10 =
      (2 ^ 16 * (2 ^ 16 * (d * 103) + c * 103) * 1 + b * 103) / 2 ^ 10 := by rw [Nat.mul_one]
  rw [lane16 _ _ _ (by omega)]
  rw [show (2 ^ 16 * (d * 103) + c * 103) / 2 ^ 10 = (2 ^ 16 * (d * 103) + c * 103) / 2 ^ 10 from rfl,
    lane16 _ _ _ (by omega), show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    d10 a ha, d10 b hb, d10 c hc, d10 d hd]
  omega

/-- The 8 digit bytes of `x < 10 ^ 8`, the most significant in byte 0. -/
def SW (x : Nat) : Nat :=
  x / 10000000 % 10 + 2 ^ 8 * (x / 1000000 % 10) + 2 ^ 16 * (x / 100000 % 10) +
    2 ^ 24 * (x / 10000 % 10) + 2 ^ 32 * (x / 1000 % 10) + 2 ^ 40 * (x / 100 % 10) +
    2 ^ 48 * (x / 10 % 10) + 2 ^ 56 * (x % 10)

theorem s_y' (a b c d : Nat) (ha : a < 100) (hb : b < 100) (hc : c < 100) (hd : d < 100) :
    (2 ^ 8 * (2 ^ 48 * d + 2 ^ 32 * c + 2 ^ 16 * b + a) +
      (2 ^ 48 * (d / 10) + 2 ^ 32 * (c / 10) + 2 ^ 16 * (b / 10) + a / 10) * 18446744073709549057) % 2 ^ 64 =
    a / 10 + 2 ^ 8 * (a % 10) + 2 ^ 16 * (b / 10) + 2 ^ 24 * (b % 10) + 2 ^ 32 * (c / 10) +
      2 ^ 40 * (c % 10) + 2 ^ 48 * (d / 10) + 2 ^ 56 * (d % 10) := by
  generalize ht : 2 ^ 48 * (d / 10) + 2 ^ 32 * (c / 10) + 2 ^ 16 * (b / 10) + a / 10 = t
  have e : 2 ^ 8 * (2 ^ 48 * d + 2 ^ 32 * c + 2 ^ 16 * b + a) + t * 18446744073709549057 =
      (a / 10 + 2 ^ 8 * (a % 10) + 2 ^ 16 * (b / 10) + 2 ^ 24 * (b % 10) + 2 ^ 32 * (c / 10) +
      2 ^ 40 * (c % 10) + 2 ^ 48 * (d / 10) + 2 ^ 56 * (d % 10)) + 2 ^ 64 * t := by
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem s_y (x : Nat) (hx : x < 100000000) :
    (2 ^ 8 * (2 ^ 48 * (x % 10000 % 100) + 2 ^ 32 * (x % 10000 / 100) + 2 ^ 16 * (x / 10000 % 100) +
        x / 10000 / 100) +
      (2 ^ 48 * (x % 10000 % 100 / 10) + 2 ^ 32 * (x % 10000 / 100 / 10) + 2 ^ 16 * (x / 10000 % 100 / 10) +
        x / 10000 / 100 / 10) * 18446744073709549057) % 2 ^ 64 = SW x := by
  rw [s_y' _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  unfold SW
  have e1 : x / 10000 / 100 / 10 = x / 10000000 % 10 := by omega
  have e2 : x / 10000 / 100 % 10 = x / 1000000 % 10 := by omega
  have e3 : x / 10000 % 100 / 10 = x / 100000 % 10 := by omega
  have e4 : x / 10000 % 100 % 10 = x / 10000 % 10 := by omega
  have e5 : x % 10000 / 100 / 10 = x / 1000 % 10 := by omega
  have e6 : x % 10000 / 100 % 10 = x / 100 % 10 := by omega
  have e7 : x % 10000 % 100 / 10 = x / 10 % 10 := by omega
  have e8 : x % 10000 % 100 % 10 = x % 10 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

theorem SW_lt (x : Nat) : SW x < 2 ^ 64 := by unfold SW; omega

/-! ## The lowest set bit -/

theorem and_2 (a b e f : Nat) (he : e < 2) (hf : f < 2) :
    (2 * a + e) &&& (2 * b + f) = 2 * (a &&& b) + (e &&& f) := by
  have hef : e &&& f < 2 := Nat.lt_of_le_of_lt Nat.and_le_left he
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;>
      simp <;> omega
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show (2 * a + e) / 2 = a by omega, show (2 * b + f) / 2 = b by omega,
      show (2 * (a &&& b) + (e &&& f)) / 2 = a &&& b by omega, Nat.testBit_and]

theorem and_compl : ∀ k a b : Nat, a + b + 1 = 2 ^ k → a &&& b = 0
  | 0, a, b, h => by
    rw [show a = 0 by simp at h; omega, show b = 0 by simp at h; omega]; rfl
  | k + 1, a, b, h => by
    have ih := and_compl k (a / 2) (b / 2) (by rw [Nat.pow_succ] at h; omega)
    rw [show a = 2 * (a / 2) + a % 2 by omega, show b = 2 * (b / 2) + b % 2 by omega,
      and_2 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), ih]
    rw [Nat.pow_succ] at h
    rcases (by omega : a % 2 = 0 ∧ b % 2 = 1 ∨ a % 2 = 1 ∧ b % 2 = 0) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> rfl

theorem and_odd (m o : Nat) (ho : o % 2 = 1) (hm : o < 2 ^ m) : o &&& (2 ^ m - o) = 1 := by
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hm; omega
    · omega
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
  rw [show o = 2 * (o / 2) + 1 by omega, show 2 ^ (m + 1) - (2 * (o / 2) + 1) = 2 * (2 ^ m - 1 - o / 2) + 1 by
    omega, and_2 _ _ _ _ (by decide) (by decide), and_compl m _ _ (by omega)]
  rfl

theorem lowbit (j o : Nat) (ho : o % 2 = 1) (h : 2 ^ j * o < 2 ^ 64) :
    (2 ^ j * o) &&& ((2 ^ 64 - 2 ^ j * o) % 2 ^ 64) = 2 ^ j := by
  have hj : j < 64 := by
    refine Nat.lt_of_not_le fun hc => ?_
    have : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ j ≤ 2 ^ j * o := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hp : 2 ^ 64 = 2 ^ j * 2 ^ (64 - j) := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have ho' : o < 2 ^ (64 - j) := by
    rw [hp] at h; exact Nat.lt_of_mul_lt_mul_left h
  have e : (2 ^ 64 - 2 ^ j * o) % 2 ^ 64 = 2 ^ j * (2 ^ (64 - j) - o) := by
    rw [Nat.mod_eq_of_lt (by have : 0 < 2 ^ j * o := Nat.mul_pos hpos (by omega); omega), hp,
      Nat.mul_sub]
  rw [e, Nat.mul_comm (2 ^ j) o, Nat.mul_comm (2 ^ j), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_and_distrib, and_odd _ _ ho ho', Nat.shiftLeft_eq, Nat.one_mul]

end Track3.Nvw
