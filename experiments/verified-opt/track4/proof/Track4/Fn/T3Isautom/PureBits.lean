import Track4.Fn.T3Isautom.Model

/-!
# Bit lemmas for `t3_isautom`'s model

The masks of `Model.lean` bit by bit (`getMsbD`, nauty's order), and the facts about `clz` the
bit loop needs: for `x ≠ 0`, `b = clz x` is the first set bit, and clearing it makes `clz` grow
(the measure of the bit loop).
-/

namespace Track3.Isautom

open BitVec

theorem getMsbD_one_shiftLeft {s j : Nat} (_hs : s < 64) (_hj : j < 64) :
    ((1#64) <<< s).getMsbD j = decide (j + s = 63) := by
  rw [getMsbD_shiftLeft, getMsbD_eq_getLsbD]
  by_cases h : j + s < 64
  · simp only [h, decide_true, Bool.true_and, getLsbD_one]
    by_cases h' : j + s = 63
    · simp [h']
    · simp only [h', decide_false]; simp; omega
  · simp only [h, decide_false, Bool.false_and]
    symm; simp only [decide_eq_false_iff_not]; omega

theorem getMsbD_bit (c : Nat) {j : Nat} (hj : j < 64) :
    (bit c).getMsbD j = decide (j = c % 64) := by
  unfold bit
  rw [getMsbD_ushiftRight]
  have hc : c % 64 < 64 := Nat.mod_lt _ (by omega)
  by_cases h : j < c % 64
  · simp [h]; omega
  · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
    rw [getMsbD_one_shiftLeft (by omega) (by omega)]
    simp only [decide_eq_decide]; omega

theorem and_bit_ne (w : BitVec 64) (c : Nat) : (w &&& bit c != 0#64) = w.getMsbD (c % 64) := by
  have hc : c % 64 < 64 := Nat.mod_lt _ (by omega)
  by_cases h : w.getMsbD (c % 64) = true
  · rw [h]
    have hne : w &&& bit c ≠ 0#64 := by
      intro h0
      have := congrArg (fun y => y.getMsbD (c % 64)) h0
      simp only [getMsbD_and, getMsbD_bit c hc, h, getMsbD_zero] at this
      simp at this
    simpa using hne
  · have h' : w.getMsbD (c % 64) = false := by simpa using h
    rw [h']
    have h0 : w &&& bit c = 0#64 := by
      apply eq_of_getMsbD_eq
      intro j hj
      rw [getMsbD_and, getMsbD_bit c hj, getMsbD_zero]
      by_cases hjc : j = c % 64
      · subst hjc; simp [h']
      · simp [hjc]
    simp [h0]

theorem getMsbD_7fff {k : Nat} (hk : k < 64) :
    (0x7fffffffffffffff#64).getMsbD k = decide (k ≠ 0) := by
  rw [getMsbD_eq_getLsbD]
  simp only [hk, decide_true, Bool.true_and]
  rw [show (0x7fffffffffffffff#64) = BitVec.ofNat 64 (2 ^ 63 - 1) by decide, getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  by_cases h : k = 0
  · subst h; simp
  · simp [h]; omega

theorem getMsbD_after (i : Nat) {j : Nat} (hj : j < 64) :
    (after i).getMsbD j = decide (i % 64 < j) := by
  unfold after
  rw [getMsbD_ushiftRight]
  by_cases h : j < i % 64
  · simp [h]; omega
  · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
    rw [getMsbD_7fff (by omega)]
    simp only [decide_eq_decide]; omega

theorem clz_toNat_lt {x : BitVec 64} (hx : x ≠ 0#64) : x.clz.toNat < 64 := by
  have h := (clz_lt_iff_ne_zero (x := x)).2 hx
  rw [BitVec.lt_def] at h
  simpa using h

theorem clz_toNat_le (x : BitVec 64) : x.clz.toNat ≤ 64 := by
  have h := clz_le (x := x)
  rw [BitVec.le_def] at h
  simpa using h

theorem clz_zero : (0#64).clz.toNat = 64 := by
  rw [(clz_eq_iff_eq_zero (x := 0#64)).2 rfl]; rfl

/-- For `x ≠ 0`, position `clz x` is set. -/
theorem getMsbD_clz {x : BitVec 64} (hx : x ≠ 0#64) : x.getMsbD x.clz.toNat = true := by
  have h := getLsbD_true_clz_of_ne_zero (x := x) (by omega) hx
  have hl := clz_toNat_lt hx
  rw [getMsbD_eq_getLsbD]
  simpa [hl] using h

/-- Positions before `clz x` are clear. -/
theorem getMsbD_lt_clz {x : BitVec 64} {j : Nat} (hj : j < x.clz.toNat) : x.getMsbD j = false := by
  have hlt := toNat_lt_two_pow_sub_clz (x := x)
  have hle := clz_toNat_le x
  rw [getMsbD_eq_getLsbD]
  by_cases hj64 : j < 64
  · simp only [hj64, decide_true, Bool.true_and]
    have h2 := (toNat_lt_iff_getLsbD_eq_false (x := x) (64 - x.clz.toNat) (by omega)).1 hlt
      (63 - j - (64 - x.clz.toNat))
    rwa [show 64 - x.clz.toNat + (63 - j - (64 - x.clz.toNat)) = 64 - 1 - j by omega] at h2
  · simp [hj64]

/-- The bit the loop clears: `x ^^^ (1 <<< (63 - b))` is `x` without position `b`. -/
theorem getMsbD_clear (x : BitVec 64) {b j : Nat} (hb : b < 64) (hxb : x.getMsbD b = true)
    (hj : j < 64) :
    (x ^^^ (1#64 <<< (63 - b))).getMsbD j = (x.getMsbD j && !decide (j = b)) := by
  rw [getMsbD_xor, getMsbD_one_shiftLeft (by omega) hj]
  by_cases h : j = b
  · subst h; simp only [show j + (63 - j) = 63 by omega, decide_true]
    rw [hxb]; rfl
  · simp only [show ¬ (j + (63 - b) = 63) by omega, decide_false, Bool.xor_false, h, Bool.not_false,
      Bool.and_true]

/-- Clearing the first set bit makes `clz` grow. -/
theorem clz_lt_clz_clear {x : BitVec 64} (hx : x ≠ 0#64) :
    x.clz.toNat < (x ^^^ (1#64 <<< (63 - x.clz.toNat))).clz.toNat := by
  have hb := clz_toNat_lt hx
  by_cases hy0 : x ^^^ (1#64 <<< (63 - x.clz.toNat)) = 0#64
  · rw [hy0, clz_zero]; exact hb
  · have hc := getMsbD_clz hy0
    have hcl := clz_toNat_lt hy0
    rw [getMsbD_clear x hb (getMsbD_clz hx) hcl] at hc
    generalize (x ^^^ (1#64 <<< (63 - x.clz.toNat))).clz.toNat = c at hc hcl ⊢
    apply Nat.lt_of_not_le
    intro hle
    by_cases he : c = x.clz.toNat
    · rw [he] at hc; simp at hc
    · rw [getMsbD_lt_clz (by omega)] at hc; simp at hc

/-- `bsr`: for `x ≠ 0`, Kraken's `63 - clz x` is `63 - b` also as a number. -/
theorem bsr_toNat {x : BitVec 64} (hx : x ≠ 0#64) :
    (BitVec.ofNat 64 63 - x.clz).toNat = 63 - x.clz.toNat := by
  have h := clz_toNat_lt hx
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

end Track3.Isautom
