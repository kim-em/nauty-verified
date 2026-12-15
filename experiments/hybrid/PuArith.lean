import NautyVerified.Proofs.PutCore.Model

/-!
# Arithmetic of `nv_put_core`

The asm's per-number arithmetic (the header of `asm/nv_put_core.S`) on `x ≤ 9999`, with the
values as natural numbers: `hi = x / 100` (`hi_eq`), `m = hi + (x mod 100) 2^16` (`m_eq`,
modulo `2^64`), `t` the tens digit of each 16-bit lane (`t_eq`), `d` the four digits, most
significant first, one per byte (`d_eq`, modulo `2^64`), `tzcnt (d + 2^24) & 56 = 8 z` with
`z` the number of leading zero digits (`z8_eq`), and `v = (d + "0000\n") >> 8z`, whose eight
little-endian bytes are the model's `word x` (`vN_byte`).
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.PutCore

/-- `m`: `x / 100` in the low lane, `x mod 100` in the lane at bit 16. -/
def mN (x : Nat) : Nat := x / 100 + 65536 * (x % 100)

/-- `t`: the tens digits of the lanes of `m`. -/
def tN (x : Nat) : Nat := x / 1000 + 65536 * (x % 100 / 10)

/-- `d`: the four decimal digits of `x`, most significant in byte 0. -/
def dN (x : Nat) : Nat := x / 1000 + 256 * (x / 100 % 10) + 65536 * (x % 100 / 10) + 16777216 * (x % 10)

/-- The number of leading zero digits of `x` among four. -/
def zN (x : Nat) : Nat := if x < 10 then 3 else if x < 100 then 2 else if x < 1000 then 1 else 0

/-- `"0000\n"` as a little-endian word: `0x0A30303030`. -/
def ascii : Nat := 0x0A30303030

/-- `v`: the stored word, `(d + "0000\n") >> 8z`. -/
def vN (x : Nat) : Nat := (dN x + ascii) / 2 ^ (8 * zN x)


theorem toNat_ofNat_lt (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The four decimal digits of `x ≤ 9999`. -/
theorem digits (x : Nat) (hx : x ≤ 9999) :
    ∃ d0 d1 d2 d3, d0 < 10 ∧ d1 < 10 ∧ d2 < 10 ∧ d3 < 10 ∧ x = 1000 * d0 + 100 * d1 + 10 * d2 + d3 :=
  ⟨x / 1000, x / 100 % 10, x / 10 % 10, x % 10, by omega, by omega, by omega, by omega, by omega⟩

section
variable {d0 d1 d2 d3 : Nat} (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10)
include h0 h1 h2 h3
theorem dg_div100 : (1000 * d0 + 100 * d1 + 10 * d2 + d3) / 100 = 10 * d0 + d1 := by omega
theorem dg_mod100 : (1000 * d0 + 100 * d1 + 10 * d2 + d3) % 100 = 10 * d2 + d3 := by omega
theorem dg_div1000 : (1000 * d0 + 100 * d1 + 10 * d2 + d3) / 1000 = d0 := by omega
theorem dg_mod10 : (1000 * d0 + 100 * d1 + 10 * d2 + d3) % 10 = d3 := by omega
end

theorem dg_div10 {a b : Nat} (hb : b < 10) : (10 * a + b) / 10 = a := by omega
theorem dg_mod10' {a b : Nat} (hb : b < 10) : (10 * a + b) % 10 = b := by omega

/-- The digits of `x` in `mN`, `tN`, `dN`. -/
theorem mN_dg {d0 d1 d2 d3 : Nat} (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10) :
    mN (1000 * d0 + 100 * d1 + 10 * d2 + d3) = 10 * d0 + d1 + 65536 * (10 * d2 + d3) := by
  unfold mN; rw [dg_div100 h0 h1 h2 h3, dg_mod100 h0 h1 h2 h3]

theorem tN_dg {d0 d1 d2 d3 : Nat} (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10) :
    tN (1000 * d0 + 100 * d1 + 10 * d2 + d3) = d0 + 65536 * d2 := by
  unfold tN; rw [dg_div1000 h0 h1 h2 h3, dg_mod100 h0 h1 h2 h3, dg_div10 h3]

theorem dN_dg {d0 d1 d2 d3 : Nat} (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10) :
    dN (1000 * d0 + 100 * d1 + 10 * d2 + d3) = d0 + 256 * d1 + 65536 * d2 + 16777216 * d3 := by
  unfold dN
  rw [dg_div1000 h0 h1 h2 h3, dg_div100 h0 h1 h2 h3, dg_mod100 h0 h1 h2 h3, dg_div10 h3, dg_mod10' h1,
    dg_mod10 h0 h1 h2 h3]

/-- `(x * 5243) >> 19 = x / 100`. -/
theorem hi_eq (x : Nat) (hx : x ≤ 9999) :
    (BitVec.ofNat 64 (5243 * x)).ushiftRight 19 = BitVec.ofNat 64 (x / 100) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt _ (by omega),
    toNat_ofNat_lt _ (by omega)]
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
  rw [dg_div100 h0 h1 h2 h3]
  omega

/-- `m = (x << 16) + hi * (1 - 100 * 2^16)` modulo `2^64` (the immediate is `2^64 - 6553599`). -/
theorem m_eq (x : Nat) (hx : x ≤ 9999) :
    BitVec.ofNat 64 (x / 100) * 18446744073702998017#64 + BitVec.ofNat 64 x <<< 16 = BitVec.ofNat 64 (mN x) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, mN_dg h0 h1 h2 h3,
    dg_div100 h0 h1 h2 h3, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega),
    toNat_ofNat_lt _ (by omega)]
  omega

/-- The mask of the two lanes' low nibbles, on the values that occur. -/
theorem lanes_and : ∀ a < 10, ∀ b < 10, ∀ c < 10,
    (65536 * a + 64 * (6 * a + 103 * b) + c) &&& 983055 = c + 65536 * a := by
  decide +kernel

/-- `t = ((m * 103) >> 10) & 0x000f000f`, as `andl` (32 bits, zero-extended). -/
theorem t_eq (x : Nat) (hx : x ≤ 9999) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((BitVec.ofNat 64 (mN x) * 103#64).ushiftRight 10) &&& 983055#32) =
      BitVec.ofNat 64 (tN x) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
  rw [mN_dg h0 h1 h2 h3, tN_dg h0 h1 h2 h3]
  have hu : (10 * d0 + d1 + 65536 * (10 * d2 + d3)) * 103 / 1024 =
      65536 * d2 + 64 * (6 * d2 + 103 * d3) + d0 := by omega
  rw [BitVec.ushiftRight_eq, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, toNat_ofNat_lt _ (by omega),
    show (103#64).toNat = 103 from rfl, Nat.mod_eq_of_lt (show (10 * d0 + d1 + 65536 * (10 * d2 + d3)) * 103 < 2 ^ 64 by omega),
    show (2 : Nat) ^ 10 = 1024 from rfl, hu, Nat.mod_eq_of_lt (show 65536 * d2 + 64 * (6 * d2 + 103 * d3) + d0 < 2 ^ 32 by omega),
    show (983055#32).toNat = 983055 from rfl, lanes_and _ h2 _ h3 _ h0, toNat_ofNat_lt _ (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `d = (m << 8) + t * (1 - 10 * 2^8)` modulo `2^64` (the immediate is `2^64 - 2559`). -/
theorem d_eq (x : Nat) (hx : x ≤ 9999) :
    BitVec.ofNat 64 (tN x) * 18446744073709549057#64 + BitVec.ofNat 64 (mN x) <<< 8 = BitVec.ofNat 64 (dN x) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, tN_dg h0 h1 h2 h3,
    mN_dg h0 h1 h2 h3, dN_dg h0 h1 h2 h3, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega),
    toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
  simp only [Nat.reducePow, Nat.reduceSub]
  omega

theorem zN_le (x : Nat) : zN x ≤ 3 := by
  unfold zN
  by_cases a : x < 10 <;> by_cases b : x < 100 <;> by_cases c : x < 1000 <;> simp [a, b, c]

/-- The stored word, as `ushiftRight` of the sum by `8z`. -/
theorem v_eq (x : Nat) (hx : x ≤ 9999) (c : Nat) (hc : c = 8 * zN x) :
    (BitVec.ofNat 64 (dN x) + BitVec.ofNat 64 ascii).ushiftRight c = BitVec.ofNat 64 (vN x) := by
  apply BitVec.eq_of_toNat_eq
  have hd : dN x < 2 ^ 32 := by
    obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
    rw [dN_dg h0 h1 h2 h3]; omega
  have ha : ascii < 2 ^ 40 := by unfold ascii; omega
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega), Nat.mod_eq_of_lt (by omega), hc,
    show vN x = (dN x + ascii) / 2 ^ (8 * zN x) from rfl,
    toNat_ofNat_lt _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]

theorem text_length (x : Nat) : (text x).length = 5 - zN x := by
  unfold text zN
  by_cases a : x < 10 <;> by_cases b : x < 100 <;> by_cases c : x < 1000 <;> simp [a, b, c]

theorem dg_div10_10 {d0 d1 d2 d3 : Nat} (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10) :
    (1000 * d0 + 100 * d1 + 10 * d2 + d3) / 10 % 10 = d2 := by omega
theorem dg_div100_10 {d0 d1 d2 d3 : Nat} (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10) :
    (1000 * d0 + 100 * d1 + 10 * d2 + d3) / 100 % 10 = d1 := by omega
theorem dg3_div100 {d1 d2 d3 : Nat} (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10) :
    (100 * d1 + 10 * d2 + d3) / 100 = d1 := by omega
theorem dg3_div10_10 {d1 d2 d3 : Nat} (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10) :
    (100 * d1 + 10 * d2 + d3) / 10 % 10 = d2 := by omega
theorem dg3_mod10 {d1 d2 d3 : Nat} (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10) :
    (100 * d1 + 10 * d2 + d3) % 10 = d3 := by omega

/-- The little-endian bytes of a five-byte value. -/
theorem bytes5 {b0 b1 b2 b3 b4 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (k : Nat) :
    (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4) / 256 ^ k % 256 =
      [b0, b1, b2, b3, b4].getD k 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | rfl | rfl | hk
  · simp <;> omega
  · simp <;> omega
  · simp <;> omega
  · simp <;> omega
  · simp <;> omega
  · have : 256 ^ 5 ≤ 256 ^ k := Nat.pow_le_pow_right (by decide) hk
    rw [Nat.div_eq_of_lt (by omega)]
    simp [List.getD_eq_getElem?_getD, show 5 ≤ k from hk]

/-- The bytes of `v`: those of `d + "0000\n"` from byte `z` on. -/
theorem vN_byte' (x : Nat) (hx : x ≤ 9999) (k : Nat) :
    vN x / 256 ^ k % 256 =
      [48 + x / 1000, 48 + x / 100 % 10, 48 + x / 10 % 10, 48 + x % 10, 10].getD (zN x + k) 0 := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
  unfold vN
  rw [dN_dg h0 h1 h2 h3, Nat.div_div_eq_div_mul, show 2 ^ (8 * zN _) = 256 ^ zN (1000 * d0 + 100 * d1 + 10 * d2 + d3) by
    rw [Nat.pow_mul], ← Nat.pow_add, dg_div1000 h0 h1 h2 h3, dg_div100_10 h0 h1 h2 h3,
    dg_div10_10 h0 h1 h2 h3, dg_mod10 h0 h1 h2 h3]
  rw [show d0 + 256 * d1 + 65536 * d2 + 16777216 * d3 + ascii =
      (48 + d0) + 256 * (48 + d1) + 65536 * (48 + d2) + 16777216 * (48 + d3) + 4294967296 * 10 by
    unfold ascii; omega]
  exact bytes5 (by omega) (by omega) (by omega) (by omega) (by omega) _

/-- The eight bytes of `v` are `word x`. -/
theorem vN_byte (x : Nat) (hx : x ≤ 9999) (k : Nat) (hk : k < 8) :
    vN x / 256 ^ k % 256 = (word x).getD k 0 := by
  rw [vN_byte' x hx]
  unfold word text zN
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  by_cases a : x < 10
  · have e4 : x % 10 = x := by omega
    simp only [a, ite_true, e4]
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  by_cases b : x < 100
  · have e3 : x / 10 % 10 = x / 10 := by omega
    simp only [a, b, ite_true, ite_false, e3]
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  by_cases c : x < 1000
  · have e2 : x / 100 % 10 = x / 100 := by omega
    simp only [a, b, c, ite_true, ite_false, e2]
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [a, b, c, ite_false]
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## `tzcnt` -/

/-- `ctz x` lies in `[b, b + 8)` when the bits below `b` are clear and some bit below `b + 8`
is set. -/
theorem ctz_range (x : BitVec 64) (b : Nat) (h0 : x.toNat % 2 ^ b = 0) (h1 : x.toNat % 2 ^ (b + 8) ≠ 0) :
    b ≤ x.ctz.toNat ∧ x.ctz.toNat < b + 8 := by
  have hx : x ≠ 0#64 := by
    rintro rfl; simp at h1
  have ht := BitVec.getLsbD_true_ctz_of_ne_zero hx
  constructor
  · apply Nat.le_of_not_lt
    intro hlt
    have := Nat.testBit_mod_two_pow x.toNat b x.ctz.toNat
    rw [h0, Nat.zero_testBit, decide_eq_true hlt, Bool.true_and] at this
    rw [BitVec.getLsbD, ← this] at ht
    cases ht
  · apply Nat.lt_of_not_le
    intro hle
    apply h1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < b + 8
    · rw [decide_eq_true hi, Bool.true_and]
      exact BitVec.getLsbD_false_of_lt_ctz (by omega)
    · rw [decide_eq_false hi, Bool.false_and]

theorem and56 : ∀ t < 32, t &&& 56 = t / 8 * 8 := by decide +kernel

/-- The bytes of `d + 2^24` below the first nonzero digit are zero. -/
theorem lead_bytes (x : Nat) (hx : x ≤ 9999) :
    (dN x + 16777216) % 2 ^ (8 * zN x) = 0 ∧ (dN x + 16777216) % 2 ^ (8 * zN x + 8) ≠ 0 := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
  rw [dN_dg h0 h1 h2 h3]
  unfold zN
  by_cases a : 1000 * d0 + 100 * d1 + 10 * d2 + d3 < 10
  · rw [if_pos a]
    obtain rfl : d0 = 0 := by omega
    obtain rfl : d1 = 0 := by omega
    obtain rfl : d2 = 0 := by omega
    constructor <;> omega
  by_cases b : 1000 * d0 + 100 * d1 + 10 * d2 + d3 < 100
  · rw [if_neg a, if_pos b]
    obtain rfl : d0 = 0 := by omega
    obtain rfl : d1 = 0 := by omega
    have : d2 ≠ 0 := by omega
    constructor <;> omega
  by_cases c : 1000 * d0 + 100 * d1 + 10 * d2 + d3 < 1000
  · rw [if_neg a, if_neg b, if_pos c]
    obtain rfl : d0 = 0 := by omega
    have : d1 ≠ 0 := by omega
    constructor <;> omega
  · rw [if_neg a, if_neg b, if_neg c]
    have : d0 ≠ 0 := by omega
    constructor <;> omega

/-- `z8 = tzcnt(d + 2^24) & 56 = 8 z`, as `andl` (32 bits, zero-extended). -/
theorem z8_eq (x : Nat) (hx : x ≤ 9999) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (dN x) + 16777216#64).ctz &&& 56#32) =
      BitVec.ofNat 64 (8 * zN x) := by
  have hd : dN x < 2 ^ 32 := by
    obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
    rw [dN_dg h0 h1 h2 h3]; omega
  have hc : (BitVec.ofNat 64 (dN x) + 16777216#64).toNat = dN x + 16777216 := by
    rw [BitVec.toNat_add, toNat_ofNat_lt _ (by omega), show (16777216#64).toNat = 16777216 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨l0, l1⟩ := lead_bytes x hx
  rw [← hc] at l0 l1
  obtain ⟨r0, r1⟩ := ctz_range _ _ l0 l1
  have hz := zN_le x
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, show (56#32).toNat = 56 from rfl,
    Nat.mod_eq_of_lt (show (BitVec.ofNat 64 (dN x) + 16777216#64).ctz.toNat < 2 ^ 32 by omega),
    and56 _ (by omega), toNat_ofNat_lt _ (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end NautyVerified.Hybrid.PuAsm
