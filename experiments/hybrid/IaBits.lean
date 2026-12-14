import NautyVerified.Proofs.IsautomCore.Model

/-!
# Bit facts for `isautom_core`

The asm's bit search against the model's: `lzcnt` gives `b = clz x`, which is the C's six-step
search `clzOf x` (`clz_eq_clzOf`); clearing bit `63 - b` with `xor` by `(1 << 63) >> b` is
`setwd &= BITMASK(b)` (`clear_eq_top`, via `clear_eq`); the sign bit of `pgp[p >> 6] << (p & 63)` is `ISELEMENT`
(`isElt_msb`). The bits loop terminates within the model's 64 rounds (`bits_*`).
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.IsautomCore
open NautyVerified.RefineCells (isElt bit)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec)

theorem getMsbD_one (j : Nat) : (1#64).getMsbD j = decide (j = 63) := by
  rw [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_one]
  by_cases h : j < 64
  · simp only [h, decide_true, Bool.true_and]
    by_cases h' : j = 63 <;> simp [h'] <;> omega
  · simp only [h, decide_false, Bool.false_and]
    simp; omega

theorem mask_bits : ∀ t < 64, (0x7FFFFFFFFFFFFFFF#64).getMsbD t = decide (0 < t) := by decide

theorem getMsbD_bitmask (c j : Nat) (hj : j < 64) : (bitmask c).getMsbD j = decide (c < j) := by
  unfold bitmask
  rw [BitVec.getMsbD_ushiftRight]
  by_cases h : j < c
  · simp [h, hj]; omega
  · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
    rw [mask_bits _ (by omega)]
    by_cases h' : c < j <;> simp [h'] <;> omega

/-- The bits of `x` are all clear. -/
theorem eq_zero_of_msb {x : BitVec 64} (h : ∀ j < 64, x.getMsbD j = false) : x = 0 := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [h i hi]; simp

/-- The leading zeros counted by `clz` are those counted by the C's search. -/
theorem clz_eq_clzOf {x : BitVec 64} (hx : x ≠ 0) : x.clz.toNat = clzOf x := by
  obtain ⟨hlt, hset, hbefore⟩ := clzOf_spec hx
  have hcl : x.clz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.clz_lt_iff_ne_zero.mpr hx
  have h1 := BitVec.getLsbD_true_clz_of_ne_zero (w := 64) (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  -- bit `clz` is set, so `clzOf ≤ clz`
  have a : clzOf x ≤ x.clz.toNat := by
    apply Nat.le_of_not_lt
    intro hc
    have := hbefore _ hc
    rw [BitVec.getMsbD_eq_getLsbD] at this
    simp only [show x.clz.toNat < 64 from hcl, decide_true, Bool.true_and] at this
    rw [this] at h1; cases h1
  -- no bit before `clz` is set, so `clz ≤ clzOf`
  have b : x.clz.toNat ≤ clzOf x := by
    apply Nat.le_of_not_lt
    intro hc
    rw [BitVec.getMsbD_eq_getLsbD] at hset
    simp only [hlt, decide_true, Bool.true_and] at hset
    rw [← BitVec.testBit_toNat] at hset
    have : x.toNat < 2 ^ (63 - clzOf x) :=
      Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow this] at hset
    cases hset
  omega

/-- Clearing the first element: `x ^ (1 << (63 - b)) = x & BITMASK(b)`. -/
theorem clear_eq {x : BitVec 64} (hx : x ≠ 0) :
    x ^^^ (1#64 <<< (63 - clzOf x)) = x &&& bitmask (clzOf x) := by
  obtain ⟨hlt, hset, hbefore⟩ := clzOf_spec hx
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  rw [BitVec.getMsbD_xor, BitVec.getMsbD_and, BitVec.getMsbD_shiftLeft, getMsbD_one, getMsbD_bitmask _ _ hj]
  by_cases h1 : j < clzOf x
  · rw [hbefore j h1]; simp; omega
  · by_cases h2 : j = clzOf x
    · subst h2; rw [hset]; simp; omega
    · simp only [show (j + (63 - clzOf x) = 63) = False by simp; omega, decide_false, Bool.xor_false,
        show clzOf x < j by omega, decide_true, Bool.and_true]

theorem top_shr : ∀ c : Fin 64, 0x8000000000000000#64 >>> c.val = 1#64 <<< (63 - c.val) := by decide

/-- Clearing the first element as the asm does: `x ^ ((1 << 63) >> b) = x & BITMASK(b)`. -/
theorem clear_eq_top {x : BitVec 64} (hx : x ≠ 0) :
    x ^^^ (0x8000000000000000#64 >>> clzOf x) = x &&& bitmask (clzOf x) := by
  obtain ⟨hlt, -, -⟩ := clzOf_spec hx
  rw [top_shr ⟨clzOf x, hlt⟩]
  exact clear_eq hx

/-- After clearing, no bit up to `b` is set. -/
theorem clear_before {x : BitVec 64} (j : Nat) (hj : j ≤ clzOf x) :
    (x &&& bitmask (clzOf x)).getMsbD j = false := by
  by_cases h : j < 64
  · rw [BitVec.getMsbD_and, getMsbD_bitmask _ _ h]; simp; omega
  · exact BitVec.getMsbD_of_ge _ _ (by omega)

theorem and_sub {x m : BitVec 64} {j : Nat} (h : (x &&& m).getMsbD j = true) : x.getMsbD j = true := by
  rw [BitVec.getMsbD_and] at h
  cases e : x.getMsbD j <;> simp_all

/-- `ISELEMENT(a, c)` is the sign bit of `a[SETWD(c)] << SETBT(c)`. -/
theorem isElt_msb (a : Nat → BitVec 64) (c : Nat) : isElt a c = (a (c / 64) <<< (c % 64)).msb := by
  have hk : c % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [BitVec.msb_eq_getMsbD_zero, BitVec.getMsbD_shiftLeft, Nat.zero_add]
  unfold isElt bit
  generalize a (c / 64) = y
  generalize c % 64 = k at *
  have hb : ∀ j < 64, ((1#64 <<< 63) >>> k).getMsbD j = decide (j = k) := by
    intro j hj
    rw [BitVec.getMsbD_ushiftRight, BitVec.getMsbD_shiftLeft, getMsbD_one]
    by_cases h : j < k
    · simp [h]; omega
    · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
      by_cases h' : j = k <;> simp [h'] <;> omega
  cases hy : y.getMsbD k
  · have : y &&& (1#64 <<< 63) >>> k = 0 := by
      apply eq_zero_of_msb
      intro j hj
      rw [BitVec.getMsbD_and, hb j hj]
      by_cases h : j = k
      · subst h; rw [hy]; simp
      · simp [h]
    rw [this]; rfl
  · have : y &&& (1#64 <<< 63) >>> k ≠ 0 := by
      intro e
      have := congrArg (fun z => z.getMsbD k) e
      simp only [BitVec.getMsbD_and, hb k hk, hy, decide_true, Bool.and_true] at this
      simp at this
    simpa using this

/-! ## The bits loop -/

/-- `bits` of `0`. -/
theorem bits_zero (P : Par) (gp : Nat → BitVec 64) (w : Nat) : ∀ f, bits P gp w f 0#64 = some true
  | 0 => by simp [bits]
  | _ + 1 => by simp [bits]

/-- A nonzero word whose bits before `64 - (f + 1)` are clear has its first element at or after
    `64 - (f + 1)`; after clearing it, the bits before `64 - f` are clear. -/
theorem bits_step {x : BitVec 64} {f : Nat} (hx : x ≠ 0) (h : ∀ j < 64 - (f + 1), x.getMsbD j = false) :
    ∀ j < 64 - f, (x &&& bitmask (clzOf x)).getMsbD j = false := by
  obtain ⟨hlt, hset, -⟩ := clzOf_spec hx
  have : 64 - (f + 1) ≤ clzOf x := by
    apply Nat.le_of_not_lt
    intro hc
    rw [h _ hc] at hset; cases hset
  intro j hj
  exact clear_before j (by omega)

/-- With no bit before `64 - 0 = 64`, the word is `0`. -/
theorem bits_fuel {x : BitVec 64} (h : ∀ j < 64 - 0, x.getMsbD j = false) : x = 0 :=
  eq_zero_of_msb h

end NautyVerified.Hybrid.IaAsm
