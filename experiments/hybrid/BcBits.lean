import NautyVerified.Proofs.BestcellCore.Model

/-!
# Bit facts for `bestcell_core.S`

The assembly tests bits by population counts (`popcnt`, Kraken's `BitVec.cpop`) where the
model shifts: `popcount(w & NV_BIT(a))` is bit `63 - a % 64` of `w`, the pair test is the xor
of two such bits, and `popcount(w & (NV_BIT(a) ^ NV_BIT(b)))` has that xor as its low bit.
`cpr` is `cpopNatRec x n 0`, the count of the low `n` bits, with its sum and bound laws.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.RefineCells (bit)
open NautyVerified.BestcellCore (pairTest)

/-- Pointwise addition of bit counts. -/
theorem cpr_add {x y z : BitVec 64} :
    ∀ n, (∀ i < n, (z.getLsbD i).toNat = (x.getLsbD i).toNat + (y.getLsbD i).toNat) →
      z.cpopNatRec n 0 = x.cpopNatRec n 0 + y.cpopNatRec n 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [BitVec.cpopNatRec_succ, Nat.zero_add]
    rw [BitVec.cpopNatRec_eq, BitVec.cpopNatRec_eq (x := x), BitVec.cpopNatRec_eq (x := y),
      cpr_add n (fun i hi => h i (by omega)), h n (by omega)]
    omega

theorem cpr_zero {x : BitVec 64} : ∀ n, (∀ i < n, x.getLsbD i = false) → x.cpopNatRec n 0 = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [BitVec.cpopNatRec_succ, Nat.zero_add, h n (by omega)]
    exact cpr_zero n (fun i hi => h i (by omega))

theorem cpr_pos {x : BitVec 64} : ∀ n, ∀ i < n, x.getLsbD i = true → 0 < x.cpopNatRec n 0
  | 0, _, hi, _ => by omega
  | n + 1, i, hi, h => by
    simp only [BitVec.cpopNatRec_succ, Nat.zero_add]
    rw [BitVec.cpopNatRec_eq]
    by_cases e : i = n
    · subst e; rw [h]; simp
    · have := cpr_pos n i (by omega) h; omega

theorem cpop_toNat (x : BitVec 64) : x.cpop.toNat = x.cpopNatRec 64 0 := BitVec.toNat_cpop x

theorem cpop_eq_zero (x : BitVec 64) : x.cpop = 0#64 ↔ x = 0#64 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h' : x.cpopNatRec 64 0 = 0 := by rw [← cpop_toNat, h]; rfl
    rw [BitVec.getLsbD_zero]
    cases hb : x.getLsbD i
    · rfl
    · have := cpr_pos 64 i hi hb
      omega
  · intro e; rw [e]; rfl

/-- `popcount(x & y) + popcount(x & ~y) = popcount(x)`. -/
theorem cpop_split (x y : BitVec 64) :
    (x &&& y).cpop.toNat + (x &&& ~~~y).cpop.toNat = x.cpop.toNat := by
  rw [cpop_toNat, cpop_toNat, cpop_toNat]
  refine (cpr_add 64 fun i hi => ?_).symm
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-! ## `NV_BIT` -/

theorem getLsbD_bit (a i : Nat) : (bit a).getLsbD i = decide (i + a % 64 = 63) := by
  have ha : a % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [bit, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i + a % 64 = 63
  · simp [h]; omega
  · simp [h]; intro h1 h2; omega

theorem and_bit (w : BitVec 64) (a : Nat) :
    w &&& bit a = if w.getLsbD (63 - a % 64) then bit a else 0#64 := by
  have ha : a % 64 < 64 := Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_bit]
  by_cases hw : w.getLsbD (63 - a % 64) <;>
    simp only [hw, ↓reduceIte, Bool.false_eq_true, getLsbD_bit, BitVec.getLsbD_zero]
  · by_cases h : i + a % 64 = 63
    · have : i = 63 - a % 64 := by omega
      subst this; simp [hw]
    · simp [h]
  · by_cases h : i + a % 64 = 63
    · have : i = 63 - a % 64 := by omega
      subst this; simp [hw]
    · simp [h]

theorem cpop_top_shift : ∀ c : Fin 64, ((1#64 <<< 63) >>> c.val).cpop = 1#64 := by decide

theorem cpop_bit (a : Nat) : (bit a).cpop = 1#64 :=
  cpop_top_shift ⟨a % 64, Nat.mod_lt _ (by decide)⟩

/-- `popcount(w & NV_BIT(a))` is bit `63 - a % 64` of `w`. -/
theorem cpop_and_bit (w : BitVec 64) (a : Nat) :
    (w &&& bit a).cpop = if w.getLsbD (63 - a % 64) then 1#64 else 0#64 := by
  rw [and_bit]; split
  · exact cpop_bit a
  · rfl


theorem and_one_ne (u : BitVec 64) : (u &&& 1#64 != 0#64) = u.getLsbD 0 := by
  have e : u &&& 1#64 = if u.getLsbD 0 then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases h0 : i = 0
    · subst h0; cases u.getLsbD 0 <;> rfl
    · have : (1#64).getLsbD i = false := by simp [BitVec.getLsbD_one, h0]
      rw [this]; split <;> simp [BitVec.getLsbD_one, h0]
  rw [e]; cases u.getLsbD 0 <;> rfl

/-- The model's pair test is the xor of two bits. -/
theorem pairTest_eq (gr : Nat → BitVec 64) (a b : Nat) :
    pairTest gr a b = ((gr (a / 64)).getLsbD (63 - a % 64) ^^ (gr (b / 64)).getLsbD (63 - b % 64)) := by
  unfold pairTest
  rw [and_one_ne, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  simp

/-- `.Lpair2`: the xor of two popcounts. -/
theorem pair2_d (wa wb : BitVec 64) (a b : Nat) :
    ((wa &&& bit a).cpop.setWidth 32 ^^^ (wb &&& bit b).cpop.setWidth 32) =
      if (wa.getLsbD (63 - a % 64) ^^ wb.getLsbD (63 - b % 64)) then 1#32 else 0#32 := by
  rw [cpop_and_bit, cpop_and_bit]
  cases wa.getLsbD (63 - a % 64) <;> cases wb.getLsbD (63 - b % 64) <;> rfl

theorem bit_mod (a : Nat) : bit a = bit (a % 64) := by simp [bit]

/-- `.Lpair1`: the low bit of `popcount(w & (NV_BIT(a) ^ NV_BIT(b)))`. -/
theorem pair1_d (w : BitVec 64) (a b : Nat) :
    ((w &&& (bit a ^^^ bit b)).cpop.setWidth 32 &&& 1#32) =
      if (w.getLsbD (63 - a % 64) ^^ w.getLsbD (63 - b % 64)) then 1#32 else 0#32 := by
  by_cases hab : a % 64 = b % 64
  · rw [bit_mod a, bit_mod b, hab, BitVec.xor_self, BitVec.and_zero, Bool.xor_self]; rfl
  · have hz : (w &&& (bit a ^^^ bit b)).cpop.toNat = (w &&& bit a).cpop.toNat + (w &&& bit b).cpop.toNat := by
      rw [cpop_toNat, cpop_toNat, cpop_toNat]
      apply cpr_add 64
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_bit]
      cases w.getLsbD i <;> by_cases h1 : i + a % 64 = 63 <;> by_cases h2 : i + b % 64 = 63 <;>
        simp [h1, h2] <;> omega
    have e : (w &&& (bit a ^^^ bit b)).cpop =
        BitVec.ofNat 64 ((w &&& bit a).cpop.toNat + (w &&& bit b).cpop.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have := BitVec.toNat_cpop_le (w &&& bit a); have := BitVec.toNat_cpop_le (w &&& bit b); omega
    rw [e, cpop_and_bit, cpop_and_bit]
    cases w.getLsbD (63 - a % 64) <;> cases w.getLsbD (63 - b % 64) <;> rfl

end NautyVerified.Hybrid.BcAsm
