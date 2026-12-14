/-!
# `t3s_nv_write`: the SWAR arithmetic (pure, on `Nat` and `BitVec 64`)

For `x < 10 ^ 8` (sp-iter3-design.md §3, §4):
* `c_hi`, `c_m`, `c_h`, `c_m2`, `c_t`, `c_dg`: each step of the digit word, as a `Nat` identity
  (the magic divisions `div1e4`, `div100`, `div10`, and the lanes `W4` with `lane_and`/`lane_or`);
* `c_D`: the result is `W8 (D x)`, byte `j` the digit of weight `10 ^ (7 - j)`;
* `W8_low`, `low_bit_nat`, `bv_lowbit`, `bsr_pow`: `bsr (y & -y) & 56` for `y = dg | 2 ^ 60`;
* `W8_byte`, `W8_add`: the bytes of the ASCII word.
-/

namespace Track3.SpNvWrite

/-! ## Lanes -/

theorem lane_and (j a b c d : Nat) (ha : a < 2 ^ j) (hc : c < 2 ^ j) :
    (2 ^ j * b + a) &&& (2 ^ j * d + c) = 2 ^ j * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hc)]
  split <;> simp [Nat.testBit_and]

theorem lane_or (j a b c d : Nat) (ha : a < 2 ^ j) (hc : c < 2 ^ j) :
    (2 ^ j * b + a) ||| (2 ^ j * d + c) = 2 ^ j * (b ||| d) + (a ||| c) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow ha hc)]
  split <;> simp [Nat.testBit_or]

/-- Four 16-bit lanes. -/
def W4 (a b c d : Nat) : Nat := 2 ^ 16 * (2 ^ 16 * (2 ^ 16 * d + c) + b) + a

theorem W4_or (a b c d a' b' c' d' : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (hc : c < 2 ^ 16)
    (ha' : a' < 2 ^ 16) (hb' : b' < 2 ^ 16) (hc' : c' < 2 ^ 16) :
    W4 a b c d ||| W4 a' b' c' d' = W4 (a ||| a') (b ||| b') (c ||| c') (d ||| d') := by
  unfold W4
  rw [lane_or _ _ _ _ _ ha ha', lane_or _ _ _ _ _ hb hb', lane_or _ _ _ _ _ hc hc']

/-! ## The magic divisions -/

theorem div1e4 (x : Nat) (hx : x < 10 ^ 8) : 3518437209 * x / 2 ^ 45 = x / 10000 := by
  omega

theorem div100 (v : Nat) (hv : v < 10 ^ 4) : 10486 * v / 2 ^ 20 = v / 100 := by
  omega

theorem div10 (v : Nat) (hv : v < 100) : 103 * v / 2 ^ 10 = v / 10 := by
  omega

def W8 (d : Nat → Nat) : Nat :=
  W4 (d 0 + 256 * d 1) (d 2 + 256 * d 3) (d 4 + 256 * d 5) (d 6 + 256 * d 7)

/-! ## The chain, on `Nat` -/

/-- The decimal digit of weight `10 ^ (7 - j)` (byte `j` of the digit word). -/
def D (x j : Nat) : Nat := x / 10 ^ (7 - j) % 10

theorem c_hi (x : Nat) (hx : x < 10 ^ 8) : 3518437209 * x < 2 ^ 64 ∧ 3518437209 * x / 2 ^ 45 = x / 10000 :=
  ⟨by omega, div1e4 x hx⟩

theorem c_m (x : Nat) (hx : x < 10 ^ 8) :
    2 ^ 32 * (x - 10000 * (x / 10000)) ||| x / 10000 = 2 ^ 32 * (x % 10000) + x / 10000 := by
  rw [show x - 10000 * (x / 10000) = x % 10000 by omega,
    ← Nat.two_pow_add_eq_or_of_lt (show x / 10000 < 2 ^ 32 by omega)]

theorem c_h (x : Nat) (hx : x < 10 ^ 8) :
    (2 ^ 32 * (x % 10000) + x / 10000) * 10486 < 2 ^ 64 ∧
    (2 ^ 32 * (x % 10000) + x / 10000) * 10486 / 2 ^ 20 &&& 545460846719 =
      2 ^ 32 * (x % 10000 / 100) + x / 10000 / 100 := by
  refine ⟨by omega, ?_⟩
  have hlo : x % 10000 < 10000 := by omega
  have hhi : x / 10000 < 10000 := by omega
  generalize x % 10000 = lo at *
  generalize x / 10000 = hi at *
  have hq := div100 lo hlo
  have ha := div100 hi hhi
  have d1 := Nat.div_add_mod (10486 * lo) (2 ^ 20)
  have d2 := Nat.div_add_mod (10486 * hi) (2 ^ 20)
  have d3 := Nat.mod_lt (10486 * lo) (Nat.two_pow_pos 20)
  have d4 := Nat.mod_lt (10486 * hi) (Nat.two_pow_pos 20)
  rw [hq] at d1; rw [ha] at d2
  generalize 10486 * lo % 2 ^ 20 = r at *
  generalize 10486 * hi % 2 ^ 20 = r' at *
  have e1 : (2 ^ 32 * lo + hi) * 10486 / 2 ^ 20 =
      2 ^ 32 * (lo / 100) + (2 ^ 12 * r + hi / 100) := by omega
  rw [e1, show (545460846719 : Nat) = 2 ^ 32 * (2 ^ 7 - 1) + (2 ^ 7 - 1) by decide,
    lane_and _ _ _ _ _ (by omega) (by decide), Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  have h1 : lo / 100 < 100 := by omega
  have h2 : hi / 100 < 100 := by omega
  rw [Nat.mod_eq_of_lt (show lo / 100 < 2 ^ 7 by omega),
    show 2 ^ 12 * r + hi / 100 = hi / 100 + 2 ^ 7 * (32 * r) by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show hi / 100 < 2 ^ 7 by omega)]

theorem c_m2 (x : Nat) (hx : x < 10 ^ 8) :
    2 ^ 16 * ((2 ^ 32 * (x % 10000) + x / 10000) - (2 ^ 32 * (x % 10000 / 100) + x / 10000 / 100) * 100) |||
      (2 ^ 32 * (x % 10000 / 100) + x / 10000 / 100) =
      W4 (x / 10000 / 100) (x / 10000 % 100) (x % 10000 / 100) (x % 10000 % 100) := by
  rw [show 2 ^ 16 * ((2 ^ 32 * (x % 10000) + x / 10000) - (2 ^ 32 * (x % 10000 / 100) + x / 10000 / 100) * 100)
      = W4 0 (x / 10000 % 100) 0 (x % 10000 % 100) by unfold W4; omega,
    show 2 ^ 32 * (x % 10000 / 100) + x / 10000 / 100 = W4 (x / 10000 / 100) 0 (x % 10000 / 100) 0 by
      unfold W4; omega,
    W4_or _ _ _ _ _ _ _ _ (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)]
  simp only [Nat.zero_or, Nat.or_zero]

theorem W4_and (a b c d a' b' c' d' : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (hc : c < 2 ^ 16)
    (ha' : a' < 2 ^ 16) (hb' : b' < 2 ^ 16) (hc' : c' < 2 ^ 16) :
    W4 a b c d &&& W4 a' b' c' d' = W4 (a &&& a') (b &&& b') (c &&& c') (d &&& d') := by
  unfold W4
  rw [lane_and _ _ _ _ _ ha ha', lane_and _ _ _ _ _ hb hb', lane_and _ _ _ _ _ hc hc']

theorem c_t (a b c d : Nat) (ha : a < 100) (hb : b < 100) (hc : c < 100) (hd : d < 100) :
    W4 a b c d * 103 < 2 ^ 64 ∧
    W4 a b c d * 103 / 2 ^ 10 &&& 4222189076152335 = W4 (a / 10) (b / 10) (c / 10) (d / 10) := by
  refine ⟨by unfold W4; omega, ?_⟩
  have e1 : W4 a b c d * 103 / 2 ^ 10 = W4 (a / 10 + 64 * (103 * b % 2 ^ 10))
      (b / 10 + 64 * (103 * c % 2 ^ 10)) (c / 10 + 64 * (103 * d % 2 ^ 10)) (d / 10) := by
    have := div10 a ha; have := div10 b hb; have := div10 c hc; have := div10 d hd
    unfold W4; omega
  rw [e1, show (4222189076152335 : Nat) = W4 (2 ^ 4 - 1) (2 ^ 4 - 1) (2 ^ 4 - 1) (2 ^ 4 - 1) by decide,
    W4_and _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)]
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  unfold W4; omega

theorem c_dg (a b c d : Nat) (ha : a < 100) (hb : b < 100) (hc : c < 100) (hd : d < 100) :
    2 ^ 8 * (W4 a b c d - W4 (a / 10) (b / 10) (c / 10) (d / 10) * 10) |||
      W4 (a / 10) (b / 10) (c / 10) (d / 10) =
      W4 (a / 10 + 256 * (a % 10)) (b / 10 + 256 * (b % 10)) (c / 10 + 256 * (c % 10))
        (d / 10 + 256 * (d % 10)) := by
  rw [show 2 ^ 8 * (W4 a b c d - W4 (a / 10) (b / 10) (c / 10) (d / 10) * 10) =
      W4 (2 ^ 8 * (a % 10)) (2 ^ 8 * (b % 10)) (2 ^ 8 * (c % 10)) (2 ^ 8 * (d % 10)) by unfold W4; omega,
    W4_or _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    ← Nat.two_pow_add_eq_or_of_lt (show a / 10 < 2 ^ 8 by omega),
    ← Nat.two_pow_add_eq_or_of_lt (show b / 10 < 2 ^ 8 by omega),
    ← Nat.two_pow_add_eq_or_of_lt (show c / 10 < 2 ^ 8 by omega),
    ← Nat.two_pow_add_eq_or_of_lt (show d / 10 < 2 ^ 8 by omega)]
  unfold W4; omega

theorem c_D (x : Nat) (hx : x < 10 ^ 8) :
    W4 (x / 10000 / 100 / 10 + 256 * (x / 10000 / 100 % 10))
      (x / 10000 % 100 / 10 + 256 * (x / 10000 % 100 % 10))
      (x % 10000 / 100 / 10 + 256 * (x % 10000 / 100 % 10))
      (x % 10000 % 100 / 10 + 256 * (x % 10000 % 100 % 10)) = W8 (D x) := by
  unfold W8 D; simp only [Nat.reduceSub, Nat.reducePow]
  congr 1 <;> omega


/-! ## Bytes of `W8` -/

theorem W8_byte (d : Nat → Nat) (hd : ∀ j < 8, d j < 256) (j : Nat) (hj : j < 8) :
    W8 d / 256 ^ j % 256 = d j := by
  have := hd 0 (by decide); have := hd 1 (by decide); have := hd 2 (by decide)
  have := hd 3 (by decide); have := hd 4 (by decide); have := hd 5 (by decide)
  have := hd 6 (by decide); have := hd 7 (by decide)
  unfold W8 W4
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem W8_lt (d : Nat → Nat) (hd : ∀ j < 8, d j < 128) : W8 d < 2 ^ 63 := by
  have := hd 0 (by decide); have := hd 1 (by decide); have := hd 2 (by decide)
  have := hd 3 (by decide); have := hd 4 (by decide); have := hd 5 (by decide)
  have := hd 6 (by decide); have := hd 7 (by decide)
  unfold W8 W4; omega

theorem W8_lt60 (d : Nat → Nat) (hd : ∀ j < 8, d j < 10) : W8 d < 2 ^ 60 := by
  have := hd 0 (by decide); have := hd 1 (by decide); have := hd 2 (by decide)
  have := hd 3 (by decide); have := hd 4 (by decide); have := hd 5 (by decide)
  have := hd 6 (by decide); have := hd 7 (by decide)
  unfold W8 W4; omega

theorem W8_add (d : Nat → Nat) : W8 d + 3472328296227680304 = W8 (fun j => 48 + d j) := by
  unfold W8 W4; dsimp only; omega

/-- The leading zero bytes and the first nonzero byte of `W8 d + 2 ^ 60`. -/
theorem W8_low (d : Nat → Nat) (hd : ∀ j < 8, d j < 10) (z : Nat) (hz : z < 8)
    (h0 : ∀ j < z, d j = 0) (hzn : z < 7 → d z ≠ 0) :
    (W8 d + 2 ^ 60) % 2 ^ (8 * z) = 0 ∧ (W8 d + 2 ^ 60) / 2 ^ (8 * z) % 256 ≠ 0 := by
  have := hd 0 (by decide); have := hd 1 (by decide); have := hd 2 (by decide)
  have := hd 3 (by decide); have := hd 4 (by decide); have := hd 5 (by decide)
  have := hd 6 (by decide); have := hd 7 (by decide)
  unfold W8 W4
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := hzn (by decide); omega
  · have := hzn (by decide); have := h0 0 (by decide); omega
  · have := hzn (by decide); have := h0 0 (by decide); have := h0 1 (by decide); omega
  · have := hzn (by decide); have := h0 0 (by decide); have := h0 1 (by decide)
    have := h0 2 (by decide); omega
  · have := hzn (by decide); have := h0 0 (by decide); have := h0 1 (by decide)
    have := h0 2 (by decide); have := h0 3 (by decide); omega
  · have := hzn (by decide); have := h0 0 (by decide); have := h0 1 (by decide)
    have := h0 2 (by decide); have := h0 3 (by decide); have := h0 4 (by decide); omega
  · have := hzn (by decide); have := h0 0 (by decide); have := h0 1 (by decide)
    have := h0 2 (by decide); have := h0 3 (by decide); have := h0 4 (by decide)
    have := h0 5 (by decide); omega
  · have := h0 0 (by decide); have := h0 1 (by decide)
    have := h0 2 (by decide); have := h0 3 (by decide); have := h0 4 (by decide)
    have := h0 5 (by decide); have := h0 6 (by decide); omega

/-! ## The lowest set bit and `bsr` -/

set_option maxRecDepth 100000 in
theorem lowbit_byte : ∀ b : Fin 256, b.val ≠ 0 → ∃ v : Fin 8, b.val.testBit v.val = true ∧
    ∀ u : Fin 8, u.val < v.val → b.val.testBit u.val = false := by decide

theorem low_bit_nat (Y z : Nat) (h0 : Y % 2 ^ (8 * z) = 0) (h1 : Y / 2 ^ (8 * z) % 256 ≠ 0) :
    ∃ k, k / 8 = z ∧ Y.testBit k = true ∧ ∀ j < k, Y.testBit j = false := by
  obtain ⟨v, hv1, hv2⟩ := lowbit_byte ⟨Y / 2 ^ (8 * z) % 256, Nat.mod_lt _ (by decide)⟩ h1
  have hY : Y = 2 ^ (8 * z) * (Y / 2 ^ (8 * z)) + 0 := by
    have := Nat.div_add_mod Y (2 ^ (8 * z)); omega
  have hb : ∀ u, u < 8 → (Y / 2 ^ (8 * z) % 256).testBit u = (Y / 2 ^ (8 * z)).testBit u := by
    intro u hu
    rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]; simp [hu]
  refine ⟨8 * z + v.val, by omega, ?_, ?_⟩
  · rw [hY, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos _)]
    split
    · omega
    · rw [show 8 * z + v.val - 8 * z = v.val by omega, ← hb _ v.isLt]
      exact hv1
  · intro j hj
    rw [hY, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos _)]
    split
    · exact Nat.zero_testBit _
    · rw [← hb _ (by omega)]
      exact hv2 ⟨j - 8 * z, by omega⟩ (by simp; omega)

theorem bv_lowbit (y : BitVec 64) (k : Nat) (hk : k < 64) (h1 : y.getLsbD k = true)
    (h2 : ∀ j < k, y.getLsbD j = false) : y &&& -y = 1#64 <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_neg, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hi,
    decide_true]
  by_cases hik : i = k
  · subst hik
    simp only [h1, Bool.true_and, Nat.sub_self, decide_true, Bool.and_true]
    have : ¬ ∃ j, j < i ∧ y.getLsbD j = true := by
      rintro ⟨j, hj, hj2⟩; rw [h2 j hj] at hj2; cases hj2
    simp [this]
  · by_cases hlt : i < k
    · rw [h2 i hlt]; simp; omega
    · have : ∃ j, j < i ∧ y.getLsbD j = true := ⟨k, by omega, h1⟩
      simp [this]; omega

theorem bsr_pow : ∀ k : Fin 64,
    (BitVec.ofNat 64 63 - (1#64 <<< k.val).clz) &&& 56#64 = BitVec.ofNat 64 (8 * (k.val / 8)) := by
  decide

end Track3.SpNvWrite
