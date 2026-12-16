import HexGraphIso.Nauty.Invariant.OrbitComplete
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Setwords

/-! Declarations of `Track4.Fn.Refine.Prologue0` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Refine.Prologue0` imports this module. -/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap




theorem pr_toInt64 {k : Nat} (h : k < 2 ^ 63) : (BitVec.ofNat 64 k).toInt = k := by
  unfold BitVec.toInt; simp only [BitVec.toNat_ofNat]; split <;> omega

theorem pr_toNat_ofInt {c : Int} (h0 : 0 ≤ c) (h1 : c < 2 ^ 62) :
    (BitVec.ofInt 64 c).toNat = c.toNat := by
  rw [BitVec.toNat_ofInt]; omega

theorem pr_ofInt_i64 (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by
  rw [Int64.toInt, BitVec.ofInt_toInt]

/-- The `jbe` condition after `cmp %y, %x` (carry or zero): `x ≤ y`, unsigned. -/
theorem pr_jbe (x y : BitVec 64) :
    ((x - y).unsigned != x.unsigned - y.unsigned || x - y == BitVec.zero 64) =
      decide (x.toNat ≤ y.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat ≤ y.toNat
  · simp only [h, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : x.toNat = y.toNat
    · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega

end Track4.Fn.RefineP
