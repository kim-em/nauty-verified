import Track4.Fn.T3Isautom.Model

/-!
# Bit lemmas for `t3_isautom`'s model

The masks of `Model.lean` bit by bit (`getMsbD`, nauty's order), and the facts about `clz` the
bit loop needs: for `x ≠ 0`, `b = clz x` is the first set bit, and clearing it makes `clz` grow
(the measure of the iteration-3 bit loop, kept for `Order.lean`'s model of the C's order).
The facts about `lo x = popcnt(x ^ -x)` and `x &&& (x - 1)` (the iteration-8 bit step) and its
measure `mu` are at the end.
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

/-! ## The lowest set bit: `popcnt (x ^ -x)` and `x & (x - 1)` -/


theorem cpopNatRec_countP' (x : BitVec 64) :
    ∀ k, x.cpopNatRec k 0 = (List.range k).countP fun i => x.getLsbD i
  | 0 => rfl
  | k + 1 => by
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, cpopNatRec_countP' x k, List.range_succ,
      List.countP_append]
    cases h : x.getLsbD k <;> simp [h]

theorem countP_range_gt (p : Nat) : ∀ N,
    ((List.range N).countP fun i => decide (p < i)) = N - (p + 1)
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.countP_append, countP_range_gt p N]
    by_cases h : p < N <;> simp [h] <;> omega

/-- In LSB order, `x ^ -x` is the set of positions above `x`'s lowest set bit `ctz x`. -/
theorem getLsbD_xor_neg {x : BitVec 64} (hx : x ≠ 0#64) {i : Nat} (hi : i < 64) :
    (x ^^^ -x).getLsbD i = decide (x.ctz.toNat < i) := by
  rw [getLsbD_xor, getLsbD_neg]
  simp only [hi, decide_true]
  have hc := getLsbD_true_ctz_of_ne_zero hx
  by_cases h : x.ctz.toNat < i
  · have : ∃ j < i, x.getLsbD j = true := ⟨_, h, hc⟩
    simp [this, h]
  · have : ¬ ∃ j < i, x.getLsbD j = true := by
      rintro ⟨j, hj, hj'⟩
      rw [getLsbD_false_of_lt_ctz (by omega)] at hj'; simp at hj'
    simp [this, h]

theorem ctz_toNat_lt {x : BitVec 64} (hx : x ≠ 0#64) : x.ctz.toNat < 64 := by
  have h := (ctz_lt_iff_ne_zero (x := x)).2 hx
  rw [BitVec.lt_def] at h
  simpa using h

/-- `popcnt(x ^ -x) = 63 - ctz x`. -/
theorem lo_eq {x : BitVec 64} (hx : x ≠ 0#64) : lo x = 63 - x.ctz.toNat := by
  have hc := ctz_toNat_lt hx
  unfold lo
  rw [toNat_cpop, cpopNatRec_countP']
  rw [List.countP_congr (q := fun i => decide (x.ctz.toNat < i)) (fun i hi => by
    rw [getLsbD_xor_neg hx (List.mem_range.mp hi)])]
  rw [countP_range_gt]; omega

theorem lo_lt {x : BitVec 64} (hx : x ≠ 0#64) : lo x < 64 := by
  rw [lo_eq hx]; omega

/-- Position `lo x` (MSB-first) is set: it is `x`'s lowest set bit. -/
theorem getMsbD_lo {x : BitVec 64} (hx : x ≠ 0#64) : x.getMsbD (lo x) = true := by
  have hc := ctz_toNat_lt hx
  rw [getMsbD_eq_getLsbD, lo_eq hx, show 64 - 1 - (63 - x.ctz.toNat) = x.ctz.toNat by omega]
  simp only [show 63 - x.ctz.toNat < 64 by omega, decide_true, Bool.true_and]
  exact getLsbD_true_ctz_of_ne_zero hx

/-- No position after `lo x` (MSB-first) is set: `lo x` is the largest element of the word. -/
theorem getMsbD_gt_lo {x : BitVec 64} (hx : x ≠ 0#64) {j : Nat} (hj : lo x < j) :
    x.getMsbD j = false := by
  have hc := ctz_toNat_lt hx
  rw [lo_eq hx] at hj
  rw [getMsbD_eq_getLsbD]
  by_cases h64 : j < 64
  · simp only [h64, decide_true, Bool.true_and]
    exact getLsbD_false_of_lt_ctz (by omega)
  · simp [h64]

/-- In MSB order, `x ^ -x` is the set of positions before `lo x`. -/
theorem getMsbD_xor_neg {x : BitVec 64} (hx : x ≠ 0#64) {j : Nat} (hj : j < 64) :
    (x ^^^ -x).getMsbD j = decide (j < lo x) := by
  rw [getMsbD_eq_getLsbD, getLsbD_xor_neg hx (by omega), lo_eq hx]
  simp only [hj, decide_true, Bool.true_and]
  have := ctz_toNat_lt hx
  simp only [decide_eq_decide]; omega

theorem sub_one_eq_not_neg (x : BitVec 64) : x - 1#64 = ~~~(-x) := by
  rw [neg_eq_not_add, ← not_sub_one_eq_not_add_one, BitVec.not_not]

/-- `x & (x - 1)` is `x` without position `lo x`. -/
theorem getMsbD_clear_lo {x : BitVec 64} (hx : x ≠ 0#64) {j : Nat} (hj : j < 64) :
    (x &&& (x - 1#64)).getMsbD j = (x.getMsbD j && !decide (j = lo x)) := by
  have hn : (-x).getMsbD j = (x.getMsbD j ^^ decide (j < lo x)) := by
    have := getMsbD_xor_neg hx hj
    rw [getMsbD_xor] at this
    rw [← this]; cases x.getMsbD j <;> cases (-x).getMsbD j <;> rfl
  rw [getMsbD_and, sub_one_eq_not_neg, getMsbD_not, hn]
  simp only [hj, decide_true, Bool.true_and]
  by_cases hlt : j < lo x
  · have hne : j ≠ lo x := by omega
    simp only [hlt, hne, decide_true, decide_false]
    cases x.getMsbD j <;> rfl
  · simp only [hlt, decide_false, Bool.xor_false]
    by_cases he : j = lo x
    · subst he; simp
    · rw [getMsbD_gt_lo hx (by omega)]; simp

/-- The fuel measure of the bit loop: `0` for an empty word, else `lo x + 1` (at most `64`). -/
def mu (x : BitVec 64) : Nat := if x = 0#64 then 0 else lo x + 1

theorem mu_le (x : BitVec 64) : mu x ≤ 64 := by
  unfold mu; split
  · omega
  · have := lo_lt (x := x) (by assumption); omega

/-- Clearing the lowest set bit makes the measure drop. -/
theorem mu_clear_lt {x : BitVec 64} (hx : x ≠ 0#64) : mu (x &&& (x - 1#64)) < mu x := by
  unfold mu
  simp only [hx, ↓reduceIte]
  split
  · omega
  · rename_i hy
    have hb := lo_lt hx
    have hs := getMsbD_lo hy
    rw [getMsbD_clear_lo hx (lo_lt hy), Bool.and_eq_true] at hs
    have h1 : lo (x &&& (x - 1#64)) ≤ lo x := by
      apply Nat.le_of_not_lt; intro h
      rw [getMsbD_gt_lo hx h] at hs; simp at hs
    have h2 : lo (x &&& (x - 1#64)) ≠ lo x := by
      intro h; have := hs.2; simp [h] at this
    omega

end Track3.Isautom
