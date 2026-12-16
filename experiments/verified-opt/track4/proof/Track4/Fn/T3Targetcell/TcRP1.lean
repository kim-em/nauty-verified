import Track4.Fn.T3Targetcell.TcRSegs
import Track4.Fn.T3Targetcell.TcRPA
import Track4.Fn.T3Targetcell.PureBasic

/-!
# The P1 loop's `d` (two-position rows in one word)

The P1 loop (`t3_tp1` since iteration 16, `TcRTp1.lean`; before, `t3_tcR`'s `.Ltr_P1`):
`t = gp[w] & mAB; d = (t - 1 <u mAB - 1)`, `bucket[v1] += d; c2 += d`. `p1_d`: that `d` is
`ISELEMENT(gp, a) != ISELEMENT(gp, b)`.
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g32 toInt_ofNat64 ofInt_ofBytes_toBytes jb_cond)

set_option linter.unusedSimpArgs false

theorem bit_twoPow (c : Nat) : bit c = BitVec.twoPow 64 (63 - c % 64) := by
  rw [Pure.bit_eq]
  unfold NautyVerified.Spec.bitAt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

theorem twoPow_ne_zero64 {p : Nat} (hp : p < 64) : BitVec.twoPow 64 p ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_twoPow_of_lt hp] at this
  simp at this

theorem and_twoPow_ne (x : BitVec 64) {p : Nat} (hp : p < 64) :
    (x &&& BitVec.twoPow 64 p != 0#64) = x.getLsbD p := by
  rw [BitVec.and_twoPow]
  cases x.getLsbD p
  · simp
  · simp [twoPow_ne_zero64 hp]

/-- P1's `d`: with `mAB = bit a ||| bit b` (one word), `(x & mAB) - 1 <u mAB - 1` iff the two
bits of `x` differ. -/
theorem p1_d (x : BitVec 64) (a b : Nat) (hab : a / 64 = b / 64) :
    decide (((x &&& (bit a ||| bit b)) - 1#64).toNat < ((bit a ||| bit b) - 1#64).toNat) =
      ((x &&& bit a != 0#64) != (x &&& bit b != 0#64)) := by
  have hp : 63 - a % 64 < 64 := by omega
  have hq : 63 - b % 64 < 64 := by omega
  rw [bit_twoPow a, bit_twoPow b, and_twoPow_ne x hp, and_twoPow_ne x hq,
    BitVec.and_or_distrib_left, BitVec.and_twoPow, BitVec.and_twoPow]
  generalize 63 - a % 64 = p at hp
  generalize 63 - b % 64 = q at hq
  have tp := BitVec.toNat_twoPow_of_lt (w := 64) hp
  have tq := BitVec.toNat_twoPow_of_lt (w := 64) hq
  have p1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have q1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  by_cases e : p = q
  · subst e
    rw [BitVec.or_self]
    cases x.getLsbD p <;> simp [BitVec.toNat_sub] <;> omega
  · have h0 : BitVec.twoPow 64 p &&& BitVec.twoPow 64 q = 0#64 := by
      rw [BitVec.and_twoPow]
      split
      · rename_i h; rw [BitVec.getLsbD_twoPow] at h; simp at h; omega
      · rfl
    have hne : 2 ^ p ≠ 2 ^ q := by
      rcases Nat.lt_or_gt_of_ne e with h | h
      · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) h)
      · exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) h)
    have hor : (BitVec.twoPow 64 p ||| BitVec.twoPow 64 q).toNat = 2 ^ p + 2 ^ q := by
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h0, BitVec.toNat_add, tp, tq]
      have : 2 ^ p ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ q ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      omega
    cases hA : x.getLsbD p <;> cases hB : x.getLsbD q <;>
      simp only [BitVec.toNat_sub, hor, tp, tq, BitVec.toNat_or, BitVec.toNat_ofNat, ite_true,
        ite_false, Bool.false_eq_true, Nat.zero_or, Nat.or_zero] <;> simp <;> omega

section
variable [WellFormedLayout t3tcRProg]

/-- The old P1 loop's `subl %eax, (%r15,%rcx,4)` with `eax = -d` (used by W1w). -/
theorem rb_sub32 (x : Int) (dd : Nat) (h0 : 0 ≤ x) (h1 : x < 1073741824) (hd : dd ≤ 1) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) -
      BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 dd)).toInt = x + dd := by
  have e : ∀ m : BitVec 32, m - BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 dd) =
      BitVec.setWidth 32 (BitVec.ofNat 64 dd) + m := by
    rcases (show dd = 0 ∨ dd = 1 by omega) with rfl | rfl
    · intro m
      rw [show BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 0) = 0#32 by decide,
        show BitVec.setWidth 32 (BitVec.ofNat 64 0) = 0#32 by decide]
      bv_omega
    · intro m
      rw [show BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 1) = 0#32 - 1#32 by decide,
        show BitVec.setWidth 32 (BitVec.ofNat 64 1) = 1#32 by decide]
      bv_omega
  rw [e]; exact rb_add32 x dd h0 h1 hd

end

end Track3.Targetcell
