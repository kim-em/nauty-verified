import NautyVerified.Exec.Cop
import NautyVerified.Word.Repr
import NautyVerified.Proofs.IO.Block

/-!
# The operators and the word arithmetic of `nv_read`

The C operators on the types `nv_read` and `nv_read_ints` use that
`Exec.Cop` does not cover (signed `long` comparisons and additions, the
`unsigned int` digit test, the pointer and array additions with a `long`
index), each by `rfl`, and the word arithmetic: comparisons of small
`long`s, the decimal step `v * 10 + d`, the negation, and the packing and
unpacking of the cursor (`packSt`).
-/

namespace NautyVerified.Proofs.IO.Rd

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Cfrontend.Ctypes CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Word

section Cop
variable (ce : composite_env) (m : mem) (a b : attr) (x y : Lib.Integers.int64) (n i : Lib.Integers.int)
  (blk : block) (ofs : ptrofs) (t t' : type)

theorem eq_ss : sem_binary_operation ce .Oeq (.Vlong x) (Tlong .Signed a) (.Vlong y) (Tlong .Signed b) m =
    some (Val.of_bool (Lib.Integers.Int64.eq x y)) := rfl
theorem le_si : sem_binary_operation ce .Ole (.Vlong x) (Tlong .Signed a) (.Vint n) (Tint .I32 .Signed b) m =
    some (Val.of_bool (Lib.Integers.Int64.cmp .Cle x (cast_int_long .Signed n))) := rfl
theorem lt_ss : sem_binary_operation ce .Olt (.Vlong x) (Tlong .Signed a) (.Vlong y) (Tlong .Signed b) m =
    some (Val.of_bool (Lib.Integers.Int64.lt x y)) := rfl
theorem add_si : sem_binary_operation ce .Oadd (.Vlong x) (Tlong .Signed a) (.Vint n) (Tint .I32 .Signed b) m =
    some (.Vlong (Lib.Integers.Int64.add x (cast_int_long .Signed n))) := rfl
theorem mul_ui : sem_binary_operation ce .Omul (.Vlong x) (Tlong .Unsigned a) (.Vint n) (Tint .I32 .Signed b) m =
    some (.Vlong (Lib.Integers.Int64.mul x (cast_int_long .Signed n))) := rfl
theorem sub_uu : sem_binary_operation ce .Osub (.Vlong x) (Tlong .Unsigned a) (.Vlong y) (Tlong .Unsigned b) m =
    some (.Vlong (Lib.Integers.Int64.sub x y)) := rfl
theorem gt_uiui : sem_binary_operation ce .Ogt (.Vint n) (Tint .I32 .Unsigned a) (.Vint i) (Tint .I32 .Unsigned b) m =
    some (Val.of_bool (Lib.Integers.Int.ltu i n)) := rfl
theorem add_as (len : Z) : sem_binary_operation ce .Oadd (.Vptr blk ofs) (Tarray t len a) (.Vlong y) (Tlong .Signed b) m =
    some (.Vptr blk (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce t)) (Ptrofs.of_int64 y)))) := rfl
theorem add_ps : sem_binary_operation ce .Oadd (.Vptr blk ofs) (Tpointer t a) (.Vlong y) (Tlong .Signed b) m =
    some (.Vptr blk (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce t)) (Ptrofs.of_int64 y)))) := rfl
theorem cast_is : sem_cast (.Vint n) (Tint .I32 .Signed a) (Tlong .Signed b) m =
    some (.Vlong (cast_int_long .Signed n)) := rfl
theorem cast_su : sem_cast (.Vlong x) (Tlong .Signed a) (Tlong .Unsigned b) m = some (.Vlong x) := rfl
theorem cast_us : sem_cast (.Vlong x) (Tlong .Unsigned a) (Tlong .Signed b) m = some (.Vlong x) := rfl
theorem cast_ss : sem_cast (.Vlong x) (Tlong .Signed a) (Tlong .Signed b) m = some (.Vlong x) := rfl
theorem cast_iui : sem_cast (.Vint n) (Tint .I32 .Signed a) (Tint .I32 .Unsigned b) m = some (.Vint n) := rfl
theorem cast_ap (len : Z) : sem_cast (.Vptr blk ofs) (Tarray t len a) (Tpointer t' b) m =
    some (.Vptr blk ofs) := rfl
theorem cast_us_i : sem_cast (.Vlong x) (Tlong .Unsigned a) (Tint .I32 .Signed b) m =
    some (.Vint (Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned x))) := rfl
theorem shl_ui : sem_binary_operation ce .Oshl (.Vlong x) (Tlong .Unsigned a) (.Vint n) (Tint .I32 .Signed b) m =
    if Lib.Integers.Int.ltu n Lib.Integers.Int64.iwordsize' then
      some (.Vlong (Lib.Integers.Int64.shl x (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned n)))) else none := rfl
theorem shr_ui : sem_binary_operation ce .Oshr (.Vlong x) (Tlong .Unsigned a) (.Vint n) (Tint .I32 .Signed b) m =
    if Lib.Integers.Int.ltu n Lib.Integers.Int64.iwordsize' then
      some (.Vlong (Lib.Integers.Int64.shru x (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned n)))) else none := rfl
theorem and_uu : sem_binary_operation ce .Oand (.Vlong x) (Tlong .Unsigned a) (.Vlong y) (Tlong .Unsigned b) m =
    some (.Vlong (Lib.Integers.Int64.and x y)) := rfl
theorem or_uu : sem_binary_operation ce .Oor (.Vlong x) (Tlong .Unsigned a) (.Vlong y) (Tlong .Unsigned b) m =
    some (.Vlong (Lib.Integers.Int64.or x y)) := rfl
theorem cast_ib_ofbool (d : Bool) : sem_cast (Val.of_bool d) (Tint .I32 .Signed a) (Tint .IBool .Signed b) m =
    some (Val.of_bool d) := by cases d <;> rfl
theorem notbool_ofbool (d : Bool) : sem_unary_operation .Onotbool (Val.of_bool d) (Tint .I32 .Signed a) m =
    some (Val.of_bool (!d)) := by cases d <;> rfl
theorem cast_ib_zero : sem_cast (.Vint (Lib.Integers.Int.repr (zOfInt 0))) (Tint .I32 .Signed a)
    (Tint .IBool .Signed b) m = some (Val.of_bool false) := rfl
theorem bool_val_ofbool_int (d : Bool) : bool_val (Val.of_bool d) (Tint .I32 .Signed a) m = some d := by
  cases d <;> rfl
end Cop

/-! ## Words -/


theorem toNat_lr {a : Nat} (h : a < 2 ^ 64) : (bv64 (lr a)).toNat = a := by
  rw [bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega

theorem toInt_lr {a : Int} (h0 : -2 ^ 63 ≤ a) (h1 : a < 2 ^ 63) : (bv64 (lr a)).toInt = a := by
  rw [bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)

theorem lt64 (x y : Lib.Integers.int64) :
    Lib.Integers.Int64.lt x y = decide ((bv64 x).toInt < (bv64 y).toInt) := toBV_lt (by decide) x y

theorem lr_eq_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Lib.Integers.Int64.eq (lr a) (lr b) = decide (a = b) := by
  rw [bv64_eq]
  by_cases h : a = b
  · subst h; simp
  · have : bv64 (lr a) ≠ bv64 (lr b) := fun e => h (by
      have := congrArg BitVec.toNat e; rwa [toNat_lr ha, toNat_lr hb] at this)
    rw [decide_eq_false this, decide_eq_false h]

theorem lr_lt_nat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    Lib.Integers.Int64.lt (lr a) (lr b) = decide (a < b) := by
  rw [lt64, toInt_lr (by omega) (by omega), toInt_lr (by omega) (by omega)]
  simp

theorem lr_le_zero {a : Nat} (ha : a < 2 ^ 63) :
    Lib.Integers.Int64.cmp .Cle (lr a) (lr ((0 : Nat) : Int)) = decide (a = 0) := by
  show (!Lib.Integers.Int64.lt (lr ((0 : Nat) : Int)) (lr a)) = _
  rw [lr_lt_nat (by omega) ha]
  by_cases h : a = 0 <;> simp [h] <;> omega

theorem lrI_add (a b : Int) : Lib.Integers.Int64.add (lr a) (lr b) = lr (a + b) := by
  apply bv64_inj.1
  simp only [bv64_add, bv64_repr, intOfZ_zOfInt, ← BitVec.ofInt_add]

theorem lrI_mul (a b : Int) : Lib.Integers.Int64.mul (lr a) (lr b) = lr (a * b) := by
  apply bv64_inj.1
  simp only [bv64_mul, bv64_repr, intOfZ_zOfInt, ← BitVec.ofInt_mul]

theorem lrI_sub (a b : Int) : Lib.Integers.Int64.sub (lr a) (lr b) = lr (a - b) := by
  apply bv64_inj.1
  simp only [bv64_sub, bv64_repr, intOfZ_zOfInt, Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem lr_incr (a : Int) : Lib.Integers.Int64.add (lr a) (cast_int_long .Signed (ir 1)) = lr (a + 1) := by
  rw [cast_int_long_ir (by unfold InInt; omega), lrI_add]

theorem cast_ir0 : cast_int_long .Signed (ir 0) = lr ((0 : Nat) : Int) :=
  cast_int_long_ir (by unfold InInt; omega)

/-- The decimal step `v * 10 + (c - '0')`. -/
theorem lr_digit (V : Int) (b : Nat) (hb : b < 256) :
    Lib.Integers.Int64.add (Lib.Integers.Int64.mul (lr V) (cast_int_long .Signed (ir 10)))
      (cast_int_long .Signed (Lib.Integers.Int.sub (ir b) (ir 48))) = lr (V * 10 + ((b : Int) - 48)) := by
  rw [ir_sub, cast_int_long_ir (by unfold InInt; omega), cast_int_long_ir (by unfold InInt; omega),
    lrI_mul, lrI_add]

theorem one_ne_zero : Lib.Integers.Int.eq (ir 1) Lib.Integers.Int.zero = false := by decide
theorem zero_eq_zero : Lib.Integers.Int.eq (ir 0) Lib.Integers.Int.zero = true := by decide

theorem lr_neg (V : Int) : Lib.Integers.Int64.sub (Lib.Integers.Int64.repr (zOfInt 0)) (lr V) = lr (-V) := by
  rw [show Lib.Integers.Int64.repr (zOfInt 0) = lr 0 from rfl, lrI_sub, Int.zero_sub]

theorem byte_eq {b : Nat} {n : Int} (hb : b < 256) (h0 : 0 ≤ n) (hn : n < 256) :
    Lib.Integers.Int.eq (ir b) (Lib.Integers.Int.repr (zOfInt n)) = decide ((b : Int) = n) :=
  ir_eq (by unfold InInt; omega) (by unfold InInt; omega)

theorem byte_lt {b : Nat} {n : Int} (hb : b < 256) (h0 : 0 ≤ n) (hn : n < 256) :
    Lib.Integers.Int.lt (ir b) (Lib.Integers.Int.repr (zOfInt n)) = decide ((b : Int) < n) :=
  ir_lt (by unfold InInt; omega) (by unfold InInt; omega)

theorem byte_gt {b : Nat} {n : Int} (hb : b < 256) (h0 : 0 ≤ n) (hn : n < 256) :
    Lib.Integers.Int.lt (Lib.Integers.Int.repr (zOfInt n)) (ir b) = decide (n < (b : Int)) :=
  ir_lt (by unfold InInt; omega) (by unfold InInt; omega)

/-- `(unsigned int)(c - '0') > 9U`. -/
theorem not_digit_ltu {b : Nat} (hb : b < 256) :
    Lib.Integers.Int.ltu (Lib.Integers.Int.repr (zOfInt 9)) (Lib.Integers.Int.sub (ir b) (Lib.Integers.Int.repr (zOfInt 48))) =
      decide (¬ (48 ≤ b ∧ b ≤ 57)) := by
  rw [show Lib.Integers.Int.repr (zOfInt 48) = ir 48 from rfl, ir_sub, bv32_ltu, bv32_repr, bv32_ir,
    intOfZ_zOfInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  by_cases h : 48 ≤ b ∧ b ≤ 57
  · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega), decide_eq_true h]

theorem intOfZ_mod_pos (p q : Z) (hq : 0 < intOfZ q) :
    intOfZ (ZArith.BinInt.Z.modulo p q) = Int.emod (intOfZ p) (intOfZ q) := by
  simp only [ZArith.BinInt.Z.modulo, intOfZ_zOfInt]
  change (if intOfZ q = 0 then intOfZ p else if 0 < intOfZ q then Int.emod (intOfZ p) (intOfZ q) else
        let d := -intOfZ q
        let r := Int.emod (intOfZ p) d
        if r = 0 then 0 else r - d) = _
  rw [if_neg (by omega), if_pos hq]

theorem zext8_ir {b : Nat} (hb : b < 256) : Lib.Integers.Int.zero_ext (zOfInt 8) (ir b) = ir b := by
  apply bv32_inj.1
  apply BitVec.eq_of_toNat_eq
  have hu := Lib.Integers.Int.zero_ext_mod_proof_api (zOfInt 8) (ir b)
    ⟨by change (0 : Int) ≤ 8; omega, by change (8 : Int) < 32; omega⟩
  have h := congrArg intOfZ hu
  have h256 : intOfZ (two_p (zOfInt 8)) = 256 := by decide
  rw [intOfZ_Int_unsigned, intOfZ_mod_pos _ _ (by rw [h256]; omega), intOfZ_Int_unsigned, h256,
    toNat_ir (by omega) (by omega)] at h
  rw [toNat_ir (by omega) (by omega)]
  rw [show ∀ x y : Int, Int.emod x y = x % y from fun _ _ => rfl] at h
  simp only [Int.toNat_natCast] at h ⊢
  omega

theorem cast_lo32 (V : Int) : Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned (lr V)) = ir (lo32 V : Int) := by
  apply bv32_inj.1
  rw [bv32_repr, intOfZ_Int64_unsigned, bv32_ir, bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]
  unfold lo32
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have h1 : 0 ≤ V % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h2 : 0 ≤ V % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have e1 : ((V % ((2 ^ 64 : Nat) : Int)).toNat : Int) = V % 2 ^ 64 := Int.toNat_of_nonneg (by omega)
  have e2 : ((V % 2 ^ 32).toNat : Int) = V % 2 ^ 32 := Int.toNat_of_nonneg h2
  rw [e1, e2]
  omega

theorem ofs_pos (ce : composite_env) (p : Nat) :
    Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof ce (Tint .I8 .Unsigned
      { attr_volatile := true, attr_alignas := none }))) (Ptrofs.of_int64 (lr p))) =
      Ptrofs.repr (zOfInt p) := by
  apply bvp_inj.1
  rw [show sizeof ce (Tint .I8 .Unsigned { attr_volatile := true, attr_alignas := none }) = zOfInt 1 from rfl]
  simp only [bvp_add, bvp_mul, bvp_repr, bvp_zero, bvp_of_int64, bv64_repr, intOfZ_zOfInt]
  rw [← BitVec.ofInt_mul]
  simp

/-! ## The cursor word -/

theorem ltu32 : Lib.Integers.Int.ltu (ir 32) Lib.Integers.Int64.iwordsize' = true := by decide
theorem ltu48 : Lib.Integers.Int.ltu (ir 48) Lib.Integers.Int64.iwordsize' = true := by decide
theorem shN {n : Nat} (h : n < 64) :
    (bv64 (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir n)))).toNat = n := by
  rw [bv64_repr, intOfZ_Int_unsigned, toNat_ir (by omega) (by omega), Int.toNat_natCast,
    BitVec.toNat_ofInt]
  omega
theorem sh32 : (bv64 (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 32)))).toNat = 32 :=
  shN (n := 32) (by omega)
theorem sh48 : (bv64 (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 48)))).toNat = 48 :=
  shN (n := 48) (by omega)

theorem pack_nat {L P O : Nat} (hP : P < 2 ^ 16) (hO : O < 2 ^ 32) :
    (L <<< 48 ||| P <<< 32) ||| O = L * 2 ^ 48 + P * 2 ^ 32 + O := by
  have e1 : L <<< 48 ||| P <<< 32 = 2 ^ 32 * (2 ^ 16 * L + P) := by
    rw [Nat.two_pow_add_eq_or_of_lt hP, Nat.mul_comm (2 ^ 32), ← Nat.shiftLeft_eq,
      Nat.shiftLeft_or_distrib]
    rw [show L <<< 48 = (2 ^ 16 * L) <<< 32 by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm (2 ^ 16) L, Nat.mul_assoc, ← Nat.pow_add]]
  rw [e1, ← Nat.two_pow_add_eq_or_of_lt hO]
  omega

theorem packSt_lt {pos len lo : Nat} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) (ho : lo < 2 ^ 32) :
    len * 2 ^ 48 + pos * 2 ^ 32 + lo < 2 ^ 64 := by omega

theorem unpack_pos {pos len lo : Nat} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) (ho : lo < 2 ^ 32) :
    Lib.Integers.Int64.and (Lib.Integers.Int64.shru (packSt pos len lo)
      (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 32)))) (lr 65535) = lr pos := by
  apply bv64_inj.1
  apply BitVec.eq_of_toNat_eq
  unfold packSt
  rw [bv64_and, bv64_shru, sh32, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    toNat_lr (packSt_lt hp hl ho), show (65535 : Int) = ((65535 : Nat) : Int) from rfl,
    toNat_lr (by omega), toNat_lr (a := pos) (by omega), show (65535 : Nat) = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

theorem unpack_len {pos len lo : Nat} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) (ho : lo < 2 ^ 32) :
    Lib.Integers.Int64.shru (packSt pos len lo)
      (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 48))) = lr len := by
  apply bv64_inj.1
  apply BitVec.eq_of_toNat_eq
  unfold packSt
  rw [bv64_shru, sh48, BitVec.toNat_ushiftRight, toNat_lr (packSt_lt hp hl ho), toNat_lr (by omega),
    Nat.shiftRight_eq_div_pow]
  omega

theorem pack_eq {pos len lo : Nat} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) (ho : lo < 2 ^ 32)
    (w : Lib.Integers.int64) (hw : (bv64 w).toNat = lo) :
    Lib.Integers.Int64.or (Lib.Integers.Int64.or
      (Lib.Integers.Int64.shl (lr len) (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 48))))
      (Lib.Integers.Int64.shl (lr pos) (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 32))))) w =
      packSt pos len lo := by
  apply bv64_inj.1
  apply BitVec.eq_of_toNat_eq
  unfold packSt
  rw [bv64_or, bv64_or, bv64_shl, bv64_shl, sh48, sh32, BitVec.toNat_or, BitVec.toNat_or,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_lr (by omega), toNat_lr (by omega), hw,
    toNat_lr (packSt_lt hp hl ho)]
  rw [Nat.mod_eq_of_lt (a := len <<< 48) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := pos <<< 32) (by rw [Nat.shiftLeft_eq]; omega)]
  exact pack_nat hp ho

theorem lo_word (V : Int) :
    (bv64 (Lib.Integers.Int64.and (lr V) (lr 4294967295))).toNat = lo32 V := by
  rw [bv64_and, BitVec.toNat_and, show (4294967295 : Int) = ((4294967295 : Nat) : Int) from rfl,
    toNat_lr (by omega), show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]
  unfold lo32
  have h2 : 0 ≤ V % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h1 : 0 ≤ V % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  have e : ∀ n : Nat, n = (V % 2 ^ 32).toNat ↔ (n : Int) = V % 2 ^ 32 := fun n => by omega
  apply (e _).2
  rw [Int.natCast_emod, Int.toNat_of_nonneg h1]
  omega

theorem lo_zero : (bv64 (lr 0)).toNat = 0 := by decide

end NautyVerified.Proofs.IO.Rd
