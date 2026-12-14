import Track4.Sp.Fn.T3Cheapautom.Prog
import Track4.Sp.Fn.T3Cheapautom.Model
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `t3s_cheapautom`: register and flag lemmas
-/

open Kraken.X64

namespace Track3.SpCheapautom

/-- A hypothesis hidden from `kstep` (continuations). -/
structure Hk (p : Prop) : Prop where
  out : p

theorem r32 (x : BitVec 64) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = x.setWidth 32 := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem be32 (J c : Nat) (hJ : J < 2^32) (hc : c < 2^32) :
    (((BitVec.ofNat 32 J - BitVec.ofNat 32 c).unsigned !=
        (BitVec.ofNat 32 J).unsigned - (BitVec.ofNat 32 c).unsigned) ||
      (BitVec.ofNat 32 J - BitVec.ofNat 32 c == BitVec.zero 32)) = decide (J ≤ c) := by
  by_cases h : J ≤ c
  · by_cases h' : J = c
    · subst h'; simp [BitVec.zero]
    · have : J < c := by omega
      simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, h, decide_true]
      rw [Bool.or_eq_true]; left
      simp only [bne_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, BitVec.unsigned,
      BitVec.toNat_sub, BitVec.toNat_ofNat, beq_eq_false_iff_ne, ne_eq]
    refine ⟨by omega, fun he => ?_⟩
    have := congrArg BitVec.toNat he
    simp [BitVec.zero, BitVec.toNat_sub] at this; omega

theorem b32 (J c : Nat) (hJ : J < 2^32) (hc : c < 2^32) :
    ((BitVec.ofNat 32 J - BitVec.ofNat 32 c).unsigned !=
        (BitVec.ofNat 32 J).unsigned - (BitVec.ofNat 32 c).unsigned) = decide (J < c) := by
  by_cases h : J < c
  · simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, h, decide_true,
      bne_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub,
      BitVec.toNat_ofNat]; omega

theorem b64 (x c : Nat) (hx : x < 2^64) (hc : c < 2^64) :
    ((BitVec.ofNat 64 x - BitVec.ofNat 64 c).unsigned !=
        (BitVec.ofNat 64 x).unsigned - (BitVec.ofNat 64 c).unsigned) = decide (x < c) := by
  by_cases h : x < c
  · simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, h, decide_true,
      bne_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub,
      BitVec.toNat_ofNat]; omega

theorem r32_add1 (x : BitVec 64) (k : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 k) :
    1#32 + BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = BitVec.ofNat 32 (k + 1) := by
  rw [r32, h]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

end Track3.SpCheapautom
