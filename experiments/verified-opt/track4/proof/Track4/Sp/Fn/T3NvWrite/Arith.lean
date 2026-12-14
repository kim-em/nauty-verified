/-!
# `t3s_nv_write`: the digit arithmetic (pure, on `Nat`)

For `x ≤ 9999` (iteration 5, variant A2 of the measurement report): with `a = x / 100`,
`b = x % 100`,
* `c_hi`: `5243 x >> 19 = x / 100`;
* `c_m`: `(x << 16) + a (1 - 100 * 2 ^ 16) = 2 ^ 16 b + a` (mod `2 ^ 64`), two 16-bit lanes;
* `c_t`: `((103 m) >> 10) & 0xf000f = 2 ^ 16 (b / 10) + a / 10`, the tens of each lane;
* `c_w`: `(m << 8) + 0x0a30303030 + t (1 - 10 * 2 ^ 8) = WB x` (mod `2 ^ 64`), the four ASCII
  digits, most significant in the low byte, and `'\n'` in byte 4 (`WB_byte`).
-/

namespace Track3.SpNvWrite

/-! ## Lanes -/

theorem lane_and (j a b c d : Nat) (ha : a < 2 ^ j) (hc : c < 2 ^ j) :
    (2 ^ j * b + a) &&& (2 ^ j * d + c) = 2 ^ j * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hc)]
  split <;> simp [Nat.testBit_and]

/-! ## The chain, on `Nat` -/

/-- Four ASCII digits `d0 .. d3` in bytes 0 .. 3 and `'\n'` in byte 4. -/
def WB4 (d0 d1 d2 d3 : Nat) : Nat :=
  (48 + d0) + 256 * (48 + d1) + 65536 * (48 + d2) + 16777216 * (48 + d3) + 42949672960

/-- The ASCII word: the digits of `x < 10 ^ 4` (with leading zeros), most significant in the low
byte, and `'\n'` in byte 4. -/
def WB (x : Nat) : Nat := WB4 (x / 1000 % 10) (x / 100 % 10) (x / 10 % 10) (x % 10)

theorem c_hi (x : Nat) (hx : x ≤ 9999) : 5243 * x < 2 ^ 64 ∧ 5243 * x / 2 ^ 19 = x / 100 :=
  ⟨by omega, by omega⟩

theorem c_m (x : Nat) (hx : x ≤ 9999) :
    (65536 * x + x / 100 * 18446744073702998017) % 18446744073709551616 =
      65536 * (x % 100) + x / 100 := by
  omega

theorem c_t' (a b : Nat) (ha : a < 100) (hb : b < 100) :
    (65536 * b + a) * 103 / 1024 &&& 983055 = 65536 * (b / 10) + a / 10 := by
  have hV : (65536 * b + a) * 103 / 1024 = 2 ^ 16 * (b / 10) + (64 * (103 * b % 1024) + a / 10) := by
    have h1 : 103 * b / 1024 = b / 10 := by omega
    have h2 : 103 * a / 1024 = a / 10 := by omega
    omega
  rw [hV, show (983055 : Nat) = 2 ^ 16 * (2 ^ 4 - 1) + (2 ^ 4 - 1) by decide,
    lane_and _ _ _ _ _ (by omega) (by decide), Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  have hb10 : b / 10 < 10 := by omega
  have ha10 : a / 10 < 10 := by omega
  generalize 103 * b % 1024 = r
  generalize b / 10 = p at hb10 ⊢
  generalize a / 10 = q at ha10 ⊢
  omega

theorem c_t (x : Nat) (hx : x ≤ 9999) :
    (65536 * (x % 100) + x / 100) * 103 / 1024 &&& 983055 =
      65536 * (x % 100 / 10) + x / 100 / 10 :=
  c_t' _ _ (by omega) (by omega)

theorem c_w' (a b : Nat) (ha : a < 100) (hb : b < 100) :
    (256 * (65536 * b + a) + 43758137392 +
      (65536 * (b / 10) + a / 10) * 18446744073709549057) % 18446744073709551616 =
    WB4 (a / 10) (a % 10) (b / 10) (b % 10) := by
  unfold WB4; omega

theorem c_w (x : Nat) (hx : x ≤ 9999) :
    (256 * (65536 * (x % 100) + x / 100) + 43758137392 +
      (65536 * (x % 100 / 10) + x / 100 / 10) * 18446744073709549057) % 18446744073709551616 = WB x := by
  rw [c_w' _ _ (by omega) (by omega)]
  unfold WB
  rw [show x / 100 / 10 = x / 1000 % 10 by omega, show x / 100 % 10 = x / 100 % 10 from rfl,
    show x % 100 / 10 = x / 10 % 10 by omega, show x % 100 % 10 = x % 10 by omega]

theorem WB4_byte (d0 d1 d2 d3 : Nat) (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10)
    (k : Nat) (hk : k < 5) :
    WB4 d0 d1 d2 d3 / 256 ^ k % 256 =
      if k = 4 then 10 else 48 + (if k = 0 then d0 else if k = 1 then d1 else if k = 2 then d2 else d3) := by
  unfold WB4
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with h | h | h | h | h <;>
    subst h <;> simp only [Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte] <;> omega

theorem WB_lt (x : Nat) : WB x < 2 ^ 40 := by
  unfold WB WB4; omega

/-- Byte `k ≤ 4` of the ASCII word. -/
theorem WB_byte (x : Nat) (hx : x ≤ 9999) (k : Nat) (hk : k < 5) :
    WB x / 256 ^ k % 256 = if k = 4 then 10 else 48 + x / 10 ^ (3 - k) % 10 := by
  unfold WB
  rw [WB4_byte _ _ _ _ (by omega) (by omega) (by omega) (by omega) k hk]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with h | h | h | h | h <;>
    subst h <;> simp

end Track3.SpNvWrite
