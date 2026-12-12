/-!
# Condition codes after `cmp`

Kraken's `cmp a b` computes `v := a - b` with the sign flag `v.msb`, the zero
flag `v == 0` and the overflow flag `v.toInt != a.toInt - b.toInt`. These lemmas
turn the conditions of `jge`, `jg`, `jle` and `jl` into signed comparisons.
-/

namespace NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false

theorem bmod32 (y : Int) : y.bmod (2 ^ 32) =
    if y % 2 ^ 32 < 2 ^ 31 then y % 2 ^ 32 else y % 2 ^ 32 - 2 ^ 32 := by
  simp [Int.bmod]

theorem bmod64 (y : Int) : y.bmod (2 ^ 64) =
    if y % 2 ^ 64 < 2 ^ 63 then y % 2 ^ 64 else y % 2 ^ 64 - 2 ^ 64 := by
  simp [Int.bmod]

theorem sub_facts32 (a b : BitVec 32) :
    let v := a - b
    (v.msb = decide (v.toInt < 0)) ∧
      (v.toInt = if (a.toInt - b.toInt) % 2 ^ 32 < 2 ^ 31 then (a.toInt - b.toInt) % 2 ^ 32
        else (a.toInt - b.toInt) % 2 ^ 32 - 2 ^ 32) ∧
      (-2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31) ∧ (-2 ^ 31 ≤ b.toInt ∧ b.toInt < 2 ^ 31) ∧
      ((v == 0) = decide (a.toInt = b.toInt)) := by
  refine ⟨BitVec.msb_eq_toInt, by rw [BitVec.toInt_sub, bmod32], ⟨BitVec.le_toInt a, BitVec.toInt_lt⟩,
    ⟨BitVec.le_toInt b, BitVec.toInt_lt⟩, ?_⟩
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    have h' : a - b ≠ 0 := by intro e; apply h; bv_omega
    simp only [this, decide_false, beq_eq_false_iff_ne]
    exact h'

theorem sub_facts64 (a b : BitVec 64) :
    let v := a - b
    (v.msb = decide (v.toInt < 0)) ∧
      (v.toInt = if (a.toInt - b.toInt) % 2 ^ 64 < 2 ^ 63 then (a.toInt - b.toInt) % 2 ^ 64
        else (a.toInt - b.toInt) % 2 ^ 64 - 2 ^ 64) ∧
      (-2 ^ 63 ≤ a.toInt ∧ a.toInt < 2 ^ 63) ∧ (-2 ^ 63 ≤ b.toInt ∧ b.toInt < 2 ^ 63) ∧
      ((v == 0) = decide (a.toInt = b.toInt)) := by
  refine ⟨BitVec.msb_eq_toInt, by rw [BitVec.toInt_sub, bmod64], ⟨BitVec.le_toInt a, BitVec.toInt_lt⟩,
    ⟨BitVec.le_toInt b, BitVec.toInt_lt⟩, ?_⟩
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    have h' : a - b ≠ 0 := by intro e; apply h; bv_omega
    simp only [this, decide_false, beq_eq_false_iff_ne]
    exact h'

/-- `jge`: `sf == of`. -/
theorem ge32 (a b : BitVec 32) :
    ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt)) = decide (b.toInt ≤ a.toInt) := by
  obtain ⟨h1, h2, ⟨h3, h3'⟩, ⟨h4, h4'⟩, -⟩ := sub_facts32 a b
  rw [h1, h2]
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  by_cases hc : (x - y) % 2 ^ 32 < 2 ^ 31
  · rw [if_pos hc]
    simp only [Int.reducePow] at *
    by_cases p1 : (x - y) % 4294967296 < 0 <;> by_cases p2 : (x - y) % 4294967296 = x - y <;>
      by_cases h : y ≤ x <;> simp [p1, p2, h] <;> omega
  · rw [if_neg hc]
    simp only [Int.reducePow] at *
    by_cases p1 : (x - y) % 4294967296 - 4294967296 < 0 <;> by_cases p2 : (x - y) % 4294967296 - 4294967296 = x - y <;>
      by_cases h : y ≤ x <;> simp [p1, p2, h] <;> omega

/-- `jg`: `!zf && sf == of`. -/
theorem g32 (a b : BitVec 32) :
    (!((a - b) == 0) && ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt))) =
      decide (b.toInt < a.toInt) := by
  rw [ge32, (sub_facts32 a b).2.2.2.2]
  by_cases h : b.toInt < a.toInt
  · simp [h, Int.le_of_lt h, Int.ne_of_gt h]
  · by_cases h' : a.toInt = b.toInt <;> simp [h, h'] <;> omega

/-- `jl`: `sf != of`. -/
theorem l32 (a b : BitVec 32) :
    ((a - b).msb != ((a - b).toInt != a.toInt - b.toInt)) = decide (a.toInt < b.toInt) := by
  have := ge32 a b
  revert this
  cases (a - b).msb <;> cases ((a - b).toInt != a.toInt - b.toInt) <;>
    by_cases h : b.toInt ≤ a.toInt <;> simp [h] <;> omega

/-- `jle`: `sf != of || zf`. -/
theorem le32 (a b : BitVec 32) :
    (((a - b).msb != ((a - b).toInt != a.toInt - b.toInt)) || ((a - b) == 0)) =
      decide (a.toInt ≤ b.toInt) := by
  rw [l32, (sub_facts32 a b).2.2.2.2]
  by_cases h : a.toInt < b.toInt
  · simp [h, Int.le_of_lt h]
  · by_cases h' : a.toInt = b.toInt <;> simp [h, h'] <;> omega

theorem ge64 (a b : BitVec 64) :
    ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt)) = decide (b.toInt ≤ a.toInt) := by
  obtain ⟨h1, h2, ⟨h3, h3'⟩, ⟨h4, h4'⟩, -⟩ := sub_facts64 a b
  rw [h1, h2]
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  by_cases hc : (x - y) % 2 ^ 64 < 2 ^ 63
  · rw [if_pos hc]
    simp only [Int.reducePow] at *
    by_cases p1 : (x - y) % 18446744073709551616 < 0 <;> by_cases p2 : (x - y) % 18446744073709551616 = x - y <;>
      by_cases h : y ≤ x <;> simp [p1, p2, h] <;> omega
  · rw [if_neg hc]
    simp only [Int.reducePow] at *
    by_cases p1 : (x - y) % 18446744073709551616 - 18446744073709551616 < 0 <;> by_cases p2 : (x - y) % 18446744073709551616 - 18446744073709551616 = x - y <;>
      by_cases h : y ≤ x <;> simp [p1, p2, h] <;> omega

theorem l64 (a b : BitVec 64) :
    ((a - b).msb != ((a - b).toInt != a.toInt - b.toInt)) = decide (a.toInt < b.toInt) := by
  have := ge64 a b
  revert this
  cases (a - b).msb <;> cases ((a - b).toInt != a.toInt - b.toInt) <;>
    by_cases h : b.toInt ≤ a.toInt <;> simp [h] <;> omega

theorem le64 (a b : BitVec 64) :
    (((a - b).msb != ((a - b).toInt != a.toInt - b.toInt)) || ((a - b) == 0)) =
      decide (a.toInt ≤ b.toInt) := by
  rw [l64, (sub_facts64 a b).2.2.2.2]
  by_cases h : a.toInt < b.toInt
  · simp [h, Int.le_of_lt h]
  · by_cases h' : a.toInt = b.toInt <;> simp [h, h'] <;> omega

/-- Small naturals as 32- and 64-bit signed values. -/
theorem toInt_ofNat32 (c : Nat) (h : c < 2 ^ 31) : (BitVec.ofNat 32 c).toInt = c := by
  rw [BitVec.toInt_ofNat', Int.bmod, if_pos] <;> simp <;> omega

theorem toInt_ofNat64 (c : Nat) (h : c < 2 ^ 63) : (BitVec.ofNat 64 c).toInt = c := by
  rw [BitVec.toInt_ofNat', Int.bmod, if_pos] <;> simp <;> omega

theorem toInt_ofInt32 (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) : (BitVec.ofInt 32 c).toInt = c := by
  rw [BitVec.toInt_ofInt, bmod32]; split <;> omega

/-! Forms with the signed values abstracted, for rewriting conditions whose
`toInt` terms have already been simplified. -/

theorem ge32' (a b : BitVec 32) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb == ((a - b).toInt != x - y)) = decide (y ≤ x) := by
  subst hx hy; exact ge32 a b
theorem g32' (a b : BitVec 32) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    (!((a - b) == 0#32) && ((a - b).msb == ((a - b).toInt != x - y))) = decide (y < x) := by
  subst hx hy; exact g32 a b
theorem l32' (a b : BitVec 32) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb != ((a - b).toInt != x - y)) = decide (x < y) := by
  subst hx hy; exact l32 a b
theorem le32' (a b : BitVec 32) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    (((a - b).msb != ((a - b).toInt != x - y)) || ((a - b) == 0#32)) = decide (x ≤ y) := by
  subst hx hy; exact le32 a b
theorem ge64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb == ((a - b).toInt != x - y)) = decide (y ≤ x) := by
  subst hx hy; exact ge64 a b
theorem le64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    (((a - b).msb != ((a - b).toInt != x - y)) || ((a - b) == 0#64)) = decide (x ≤ y) := by
  subst hx hy; exact le64 a b

end NautyVerified.Hybrid.CellsAsm
