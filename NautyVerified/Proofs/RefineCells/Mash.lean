import NautyVerified.Proofs.RefineCells.Base

/-!
# `MASH` with an unsigned-range operand

`wp_mashU`: `longcode = MASH(longcode, a)` when `a` is an `int` whose value `i` is
only known to be below `2^32` (as `i + c1` and `bmin + cell1` are): the machine
`int` may be negative, but `MASH` keeps the low 15 bits, where it agrees with `i`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (mash)

variable {xi : ExternalCalls}

theorem mash_eqU {l i : Nat} (hl : l < 2 ^ 62) (hi : i < 4294967296) :
    Lib.Integers.Int64.and (Lib.Integers.Int64.add (Lib.Integers.Int64.xor (lr l) (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 27421))))
      (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir (i : Int)))))
      (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32767))) =
      lr (mash l i : Nat) := by
  apply bv64_inj.1
  have h1 : intOfZ (Lib.Integers.Int.signed (ir 27421)) = ((27421 : Nat) : Int) := signed_ir (by decide)
  have h2 : intOfZ (Lib.Integers.Int.signed (ir 32767)) = ((32767 : Nat) : Int) := signed_ir (by decide)
  have h3 : intOfZ (Lib.Integers.Int.signed (ir (i : Int))) =
      if i < 2147483648 then (i : Int) else (i : Int) - 4294967296 := by
    rw [intOfZ_Int_signed, bv32_ir, BitVec.toInt_ofInt]
    split <;> simp only [Int.bmod] <;> split <;> omega
  simp only [bv64_and, bv64_add, bv64_xor, bv64_repr, intOfZ_zOfInt, h1, h2, h3,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have hx : l ^^^ 27421 < 2 ^ 62 := Nat.xor_lt_two_pow hl (by decide)
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat, mash,
    BitVec.toNat_ofInt]
  rw [show (32767 : Nat) = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (27421 : Nat) % 2 ^ 64 = 27421 by decide, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega)]
  rw [show ((2 : Nat) ^ 15 - 1) % 2 ^ 64 = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  generalize l ^^^ 27421 = x at hx
  split <;> omega

/-- `longcode = MASH(longcode, a)` for `a`'s value below `2^32`. -/
theorem wp_mashU {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {a : expr}
    {l i : Nat} (hl : PTree.get dense.id.longcode le = some (.Vlong (lr l))) (hl2 : l < 2 ^ 62)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir i))) (hty : typeof a = tint)
    (hi : i < 4294967296)
    (hQ : Q.normal E0 e (PTree.set dense.id.longcode (.Vlong (lr (mash l i : Nat))) le) m) :
    Wp xi ge f (mashS a) Q e le m := by
  apply wp_set_eval
  simp only [Exec.evalExpr, ha, hty]
  simp only [hl]
  simp only [typeof, xor_sli', add_sli', and_sli']
  rw [mash_eqU hl2 hi]
  exact hQ

end NautyVerified.Proofs.RefineCells
