import NautyVerified.Proofs.PutCore.C.Syntax
import NautyVerified.Proofs.PutCore.C.Arith
import NautyVerified.Exec.Cop

/-!
# The C operators of `nv_put_core` and `nv_put_ints`, on naturals

The operator cases of the two functions (signed and unsigned `long`s, `int` constants, the
byte pointer `buf`), each by `rfl`, and the machine operations on `lr a` for a natural `a`
as the operations on naturals (`mulN`, `shruN`, `andN`, ...), as long as nothing wraps.
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Word

variable (ce : composite_env) (m : mem)

/-! ## Operator cases -/

section Cases
variable (x y : Lib.Integers.int64) (n : Lib.Integers.int)

theorem sub_uu : sem_binary_operation ce .Osub (.Vlong x) tulong (.Vlong y) tulong m =
    some (.Vlong (Lib.Integers.Int64.sub x y)) := rfl
theorem add_ss : sem_binary_operation ce .Oadd (.Vlong x) tlong (.Vlong y) tlong m =
    some (.Vlong (Lib.Integers.Int64.add x y)) := rfl
theorem sub_ss : sem_binary_operation ce .Osub (.Vlong x) tlong (.Vlong y) tlong m =
    some (.Vlong (Lib.Integers.Int64.sub x y)) := rfl
theorem add_si : sem_binary_operation ce .Oadd (.Vlong x) tlong (.Vint n) tint m =
    some (.Vlong (Lib.Integers.Int64.add x (cast_int_long .Signed n))) := rfl
theorem mul_is : sem_binary_operation ce .Omul (.Vint n) tint (.Vlong y) tlong m =
    some (.Vlong (Lib.Integers.Int64.mul (cast_int_long .Signed n) y)) := rfl
theorem shr_us : sem_binary_operation ce .Oshr (.Vlong x) tulong (.Vlong y) tlong m =
    if Lib.Integers.Int64.ltu y Lib.Integers.Int64.iwordsize then some (.Vlong (Lib.Integers.Int64.shru x y)) else none := rfl
theorem shl_si : sem_binary_operation ce .Oshl (.Vlong x) tlong (.Vint n) tint m =
    if Lib.Integers.Int.ltu n Lib.Integers.Int64.iwordsize' then
      some (.Vlong (Lib.Integers.Int64.shl x (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned n)))) else none := rfl
theorem or_ss : sem_binary_operation ce .Oor (.Vlong x) tlong (.Vlong y) tlong m =
    some (.Vlong (Lib.Integers.Int64.or x y)) := rfl
theorem gt_si : sem_binary_operation ce .Ogt (.Vlong x) tlong (.Vint n) tint m =
    some (Val.of_bool (Lib.Integers.Int64.lt (cast_int_long .Signed n) x)) := rfl
theorem ge_ss : sem_binary_operation ce .Oge (.Vlong x) tlong (.Vlong y) tlong m =
    some (Val.of_bool (!Lib.Integers.Int64.lt x y)) := rfl
theorem lt_si : sem_binary_operation ce .Olt (.Vlong x) tlong (.Vint n) tint m =
    some (Val.of_bool (Lib.Integers.Int64.lt x (cast_int_long .Signed n))) := rfl
theorem div_si : sem_binary_operation ce .Odiv (.Vlong x) tlong (.Vint n) tint m =
    if Lib.Integers.Int64.eq (cast_int_long .Signed n) Lib.Integers.Int64.zero ||
        (Lib.Integers.Int64.eq x (Lib.Integers.Int64.repr Lib.Integers.Int64.min_signed) && Lib.Integers.Int64.eq (cast_int_long .Signed n) Lib.Integers.Int64.mone)
      then none else some (.Vlong (Lib.Integers.Int64.divs x (cast_int_long .Signed n))) := rfl
theorem cast_su : sem_cast (.Vlong x) tlong tulong m = some (.Vlong x) := rfl
theorem cast_is : sem_cast (.Vint n) tint tlong m = some (.Vlong (cast_int_long .Signed n)) := rfl
theorem cast_ul_uc' : sem_cast (.Vlong x) tulong tuchar m =
    some (.Vint (Lib.Integers.Int.zero_ext (zOfInt 8) (Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned x)))) := rfl
theorem cast_uc_uc : sem_cast (.Vint n) tuchar tuchar m =
    some (.Vint (Lib.Integers.Int.zero_ext (zOfInt 8) n)) := rfl
theorem add_ps (b : block) (o : ptrofs) (t : type) :
    sem_binary_operation ce .Oadd (.Vptr b o) (tptr t) (.Vlong y) tlong m =
      some (.Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ce t)) (Ptrofs.of_int64 y)))) := rfl

end Cases

/-! ## Machine operations on naturals -/

/-- A natural as a `long`. -/
abbrev ln (a : Nat) : Lib.Integers.int64 := lr (a : Int)

theorem bv64_ln (a : Nat) : bv64 (ln a) = BitVec.ofNat 64 a := by
  rw [bv64_repr, intOfZ_zOfInt]; exact BitVec.ofInt_natCast 64 a

theorem toNat_ln {a : Nat} (h : a < 2 ^ 64) : (bv64 (ln a)).toNat = a := by
  rw [bv64_ln, BitVec.toNat_ofNat]; omega

theorem ln_eq {x : Lib.Integers.int64} {a : Nat} (h : a < 2 ^ 64) (e : (bv64 x).toNat = a) :
    x = ln a := by
  apply bv64_inj.1; apply BitVec.eq_of_toNat_eq; rw [e, toNat_ln h]

theorem addN (a b : Nat) : Lib.Integers.Int64.add (ln a) (ln b) = ln (a + b) := by
  apply bv64_inj.1; simp only [bv64_add, bv64_ln, BitVec.ofNat_add]

theorem mulN (a b : Nat) : Lib.Integers.Int64.mul (ln a) (ln b) = ln (a * b) := by
  apply bv64_inj.1; simp only [bv64_mul, bv64_ln, BitVec.ofNat_mul]

theorem subN {a b : Nat} (h : b ≤ a) : Lib.Integers.Int64.sub (ln a) (ln b) = ln (a - b) := by
  apply bv64_inj.1; simp only [bv64_sub, bv64_ln]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem shruN {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 64) :
    Lib.Integers.Int64.shru (ln a) (ln k) = ln (a / 2 ^ k) := by
  apply ln_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  rw [bv64_shru, BitVec.toNat_ushiftRight, toNat_ln ha, toNat_ln (by omega), Nat.shiftRight_eq_div_pow]

theorem shlN (a k : Nat) (hk : k < 64) : Lib.Integers.Int64.shl (ln a) (ln k) = ln (a * 2 ^ k) := by
  apply bv64_inj.1
  rw [bv64_shl, toNat_ln (by omega), bv64_ln, bv64_ln]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod]

theorem andN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Lib.Integers.Int64.and (ln a) (ln b) = ln (Nat.land a b) := by
  apply ln_eq (Nat.lt_of_le_of_lt Nat.and_le_left ha)
  rw [bv64_and, BitVec.toNat_and, toNat_ln ha, toNat_ln hb]

set_option maxRecDepth 20000 in
theorem orN {k l : Nat} (hl : l < 2 ^ 32) (hk : k * 2 ^ 32 < 2 ^ 64) :
    Lib.Integers.Int64.or (ln (k * 2 ^ 32)) (ln l) = ln (k * 2 ^ 32 + l) := by
  generalize hK : k * 2 ^ 32 = K at hk ⊢
  have h1 := toNat_ln hk
  have h2 := toNat_ln (a := l) (Nat.lt_trans hl (by decide))
  have h3 : K + l < 2 ^ 64 := by omega
  apply ln_eq h3
  rw [bv64_or, BitVec.toNat_or, h1, h2, ← hK, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt hl k).symm

theorem ltuN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Lib.Integers.Int64.ltu (ln a) (ln b) = decide (a < b) := by
  rw [bv64_ltu, toNat_ln ha, toNat_ln hb]

theorem ltN {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    Lib.Integers.Int64.lt (ln a) (ln b) = decide (a < b) := by
  rw [IO.PutAux.lt_lr (a := (a : Int)) (b := (b : Int)) (by omega) (by omega) (by omega) (by omega)]
  simp

theorem castN {a : Nat} (h : a < 2 ^ 31) : cast_int_long .Signed (ir (a : Int)) = ln a :=
  cast_int_long_ir ⟨by omega, by omega⟩

theorem unsignedN {a : Nat} (h : a < 2 ^ 64) : Lib.Integers.Int64.unsigned (ln a) = zOfInt a :=
  IO.PutAux.unsigned_lr h

end NautyVerified.Proofs.PutCore
