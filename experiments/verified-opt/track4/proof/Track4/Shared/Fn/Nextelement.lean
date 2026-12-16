import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec

/-! Declarations of `Track4.Fn.Nextelement` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Nextelement` imports this module. -/

open Kraken (Layout WellFormedLayout)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap

namespace Track4.Fn

open NautyVerified.Proofs.Nextelement

@[simp] theorem ofNat_toNat_shr0 {n : Nat} (x : BitVec n) (k : Nat) :
    BitVec.ofNat k (x.toNat >>> 0) = x.setWidth k := by
  rw [Nat.shiftRight_zero, BitVec.ofNat_toNat]

theorem ite_True' {α : Sort _} {h : Decidable True} (a b : α) : @ite α True h a b = a :=
  match h with | isTrue _ => rfl | isFalse h => (h trivial).elim

theorem ite_False' {α : Sort _} {h : Decidable False} (a b : α) : @ite α False h a b = b :=
  match h with | isFalse _ => rfl | isTrue h => h.elim

theorem msb_ofNat32 {j : Nat} (hj : j < 2^31) : (BitVec.ofNat 32 j).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega

theorem signExtend_ofNat32 {j : Nat} (hj : j < 2^31) :
    (BitVec.ofNat 32 j).signExtend 64 = BitVec.ofNat 64 j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (msb_ofNat32 hj)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat32_toNat (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

end Track4.Fn
