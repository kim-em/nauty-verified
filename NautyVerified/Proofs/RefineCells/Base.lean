import NautyVerified.Logic.Wp
import NautyVerified.Logic.Simp
import NautyVerified.Logic.PtrArith
import NautyVerified.Exec.Cop
import NautyVerified.Program.Dense
import NautyVerified.Proofs.RefineCells.Syntax
import NautyVerified.Proofs.RefineCells.Bytes

/-!
# Reading and writing `refine_cells`'s arrays

`eval_ix`/`wp_storeI`: `p[a]` for an `int *` temporary `p`; `eval_aword`,
`wp_addA`, `wp_delA`, `eval_isA`: `active[SETWD(c)]` with `NV_BIT(c)`;
`wp_mashI`: `longcode = MASH(longcode, a)`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (bit mash)

section Cop
variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
variable (ce : composite_env) (m : mem) (a b : attr) (x y : Lib.Integers.int64) (n : Lib.Integers.int)

@[simp] theorem xor_sli' : sem_binary_operation ce .Oxor (.Vlong x) (Tlong .Signed a)
    (.Vint n) (Tint .I32 .Signed b) m =
      some (.Vlong (Lib.Integers.Int64.xor x (Lib.Integers.Int64.repr (Lib.Integers.Int.signed n)))) := rfl
@[simp] theorem add_sli' : sem_binary_operation ce .Oadd (.Vlong x) (Tlong .Signed a)
    (.Vint n) (Tint .I32 .Signed b) m =
      some (.Vlong (Lib.Integers.Int64.add x (Lib.Integers.Int64.repr (Lib.Integers.Int.signed n)))) := rfl
@[simp] theorem and_sli' : sem_binary_operation ce .Oand (.Vlong x) (Tlong .Signed a)
    (.Vint n) (Tint .I32 .Signed b) m =
      some (.Vlong (Lib.Integers.Int64.and x (Lib.Integers.Int64.repr (Lib.Integers.Int.signed n)))) := rfl
@[simp] theorem sub_ll' : sem_binary_operation ce .Osub (.Vlong x) (Tlong .Unsigned a)
    (.Vlong y) (Tlong .Unsigned b) m = some (.Vlong (Lib.Integers.Int64.sub x y)) := rfl

end Cop

variable {xi : ExternalCalls}

/-- The byte offset of a pointer. -/
abbrev base (p : ptrofs) : Int := intOfZ (Ptrofs.unsigned p)

theorem base_nonneg (p : ptrofs) : 0 ≤ base p := by
  simp only [base, intOfZ_Ptrofs_unsigned]; omega

theorem base_lt (p : ptrofs) : base p < 2 ^ 64 := by
  simp only [base, intOfZ_Ptrofs_unsigned]; have := (bvp p).isLt; omega

theorem addr_int (ofs : ptrofs) {m : mem} {b : block} {vals : Nat → val} {n : Nat}
    (harr : ArrayAt m .Mint32 b (base ofs) vals n) {c : Nat} (hc : c < n) (hn : n < 2147483648) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tint)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint32 (base ofs) c := by
  apply addr_elem ofs _ .Mint32 rfl rfl (by omega)
  have hf := harr.fits
  have h4 : csize .Mint32 = 4 := rfl
  rw [h4] at hf ⊢
  unfold base at hf
  omega

theorem eval_ix {e : env} {le : temp_env} {m : mem} {bo : block} {ofs : ptrofs}
    {vals : Nat → val} {n : Nat} (harr : ArrayAt m .Mint32 bo (base ofs) vals n)
    (hn : n < 2147483648) {p : Common.AST.ident} (hp : PTree.get p le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (ix p a) = some (vals c) := by
  simp only [pi, Exec.evalExpr, hp, ha, hty]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  exact load_array harr hc (addr_int ofs harr hc hn)

theorem wp_storeI {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {bo : block}
    {ofs : ptrofs} {vals : Nat → val} {n : Nat} (harr : ArrayAt m .Mint32 bo (base ofs) vals n)
    (hn : n < 2147483648) {p : Common.AST.ident} (hp : PTree.get p le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    {rhs : expr} {x : Int} (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x)))
    (hrty : typeof rhs = tint)
    (hQ : ∀ m', Mem.store .Mint32 m bo (elemOfs .Mint32 (base ofs) c) (.Vint (ir x)) = some m' →
      ArrayAt m' .Mint32 bo (base ofs) (upd vals c (.Vint (ir x))) n → Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (ix p a) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir x)) rfl
  apply wp_assign_eval
  simp only [ix, pi, Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hrhs, hrty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode]
  show match Mem.store .Mint32 m bo (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [addr_int ofs harr hc hn, hst]
  exact hQ m' hst harr'

/-! ## The active set -/

theorem addr_word (ofs : ptrofs) {m : mem} {b : block} {vals : Nat → val} {M : Nat}
    (harr : ArrayAt m .Mint64 b (base ofs) vals M) {c : Nat} (hc : c < M) (hM : M < 2147483648) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint64 (base ofs) c := by
  apply addr_elem ofs _ .Mint64 rfl rfl (by omega)
  have hf := harr.fits
  have h8 : csize .Mint64 = 8 := rfl
  rw [h8] at hf ⊢
  unfold base at hf
  omega

/-- `c >> 6` for `0 ≤ c < 2^31`. -/
theorem eval_shr6 {e : env} {le : temp_env} {m : mem} {a : expr} {c : Nat} (hc : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (.Ebinop .Oshr a (ci 6 tint) tint) = some (.Vint (ir (c / 64 : Nat))) := by
  simp only [Exec.evalExpr, ha, hty]
  simp only [typeof, cop]
  rw [show Lib.Integers.Int.ltu (Lib.Integers.Int.repr (zOfInt 6)) Lib.Integers.Int.iwordsize = true from rfl]
  simp only [ite_true]
  rw [show Lib.Integers.Int.repr (zOfInt 6) = ir 6 from rfl, ir_shr6 ⟨by omega, by omega⟩]
  congr 3

theorem eval_aword {e : env} {le : temp_env} {m : mem} {ofs : ptrofs} {bo : block}
    {w : Nat → BitVec 64} {M : Nat} (harr : ArrayAt m .Mint64 bo (base ofs) (fun k => .Vlong (w2l (w k))) M)
    (hM : M < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (aword a) = some (.Vlong (w2l (w (c / 64)))) := by
  rw [aword, Exec.evalExpr, Exec.evalExpr, eval_shr6 hc' ha hty]
  simp only [pv, Exec.evalExpr, hp]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  exact load_array harr hc (addr_word ofs harr hc hM)

/-- `NV_BIT(c)`. -/
theorem eval_nvBit {e : env} {le : temp_env} {m : mem} {a : expr} {c : Nat} (hc : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (nvBit a) = some (.Vlong (w2l (bit c))) := by
  simp only [nvBit, Exec.evalExpr, ha, hty]
  simp only [typeof, cop]
  rw [show Lib.Integers.Int.ltu (Lib.Integers.Int.sub (Lib.Integers.Int.repr (zOfInt 64))
      (Lib.Integers.Int.repr (zOfInt 1))) Lib.Integers.Int64.iwordsize' = true from rfl]
  simp only [ite_true]
  rw [show Lib.Integers.Int.repr (zOfInt 63) = ir 63 from rfl, ir_and63 (by omega) (by omega)]
  simp only [cop]
  have hlt : Lib.Integers.Int.ltu (ir ((c : Int) % 64)) Lib.Integers.Int64.iwordsize' = true := by
    rw [bv32_ltu, toNat_ir (by omega) (by omega)]
    simp only [decide_eq_true_eq]
    show ((c : Int) % 64).toNat < (bv32 (Lib.Integers.Int.repr (zOfInt 64))).toNat
    rw [bv32_repr, intOfZ_zOfInt]; simp; omega
  rw [hlt]
  simp only [ite_true]
  congr 2
  apply bv64_inj.1
  rw [bv64_w2l, bv64_shru, bv64_shl, bit]
  simp only [bv64_repr, intOfZ_Int_unsigned, toNat_ir (a := (c : Int) % 64) (by omega) (by omega)]
  have h1 : bv64 (cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 1))) = 1#64 := rfl
  have h63 : (bv32 (Lib.Integers.Int.sub (Lib.Integers.Int.repr (zOfInt 64)) (Lib.Integers.Int.repr (zOfInt 1)))).toNat = 63 := rfl
  rw [h1, h63]
  simp only [BitVec.toNat_ofInt]
  congr 1
  omega


theorem upd_map {α β : Type} (g : α → β) (w : Nat → α) (i : Nat) (x : α) :
    (fun k => g (NautyVerified.RefineCells.upd w i x k)) = upd (fun k => g (w k)) i (g x) := by
  funext k
  simp only [NautyVerified.RefineCells.upd, upd]
  split <;> rfl

/-- The address `active + SETWD(c)`. -/
theorem lval_aword {e : env} {le : temp_env} {m : mem} {ofs : ptrofs} {bo : block}
    {vals : Nat → val} {M : Nat} (harr : ArrayAt m .Mint64 bo (base ofs) vals M)
    (hM : M < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    ∃ o, Exec.evalLvalue ge e le m (aword a) = some (bo, o, .Full) ∧
      Ptrofs.unsigned o = elemOfs .Mint64 (base ofs) (c / 64) := by
  refine ⟨_, ?_, addr_word ofs harr hc hM⟩
  rw [aword, Exec.evalLvalue, Exec.evalExpr, eval_shr6 hc' ha hty]
  simp only [pv, Exec.evalExpr, hp]
  simp only [typeof, cop]

/-- `active[SETWD(c)] = active[SETWD(c)] op NV_BIT-expression`, the new word `x`. -/
theorem wp_storeA {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {ofs : ptrofs}
    {bo : block} {w : Nat → BitVec 64} {M : Nat}
    (harr : ArrayAt m .Mint64 bo (base ofs) (fun k => .Vlong (w2l (w k))) M)
    (hM : M < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    {rhs : expr} {x : BitVec 64} (hrhs : Exec.evalExpr ge e le m rhs = some (.Vlong (w2l x)))
    (hrty : typeof rhs = tulong)
    (hQ : ∀ m', Mem.store .Mint64 m bo (elemOfs .Mint64 (base ofs) (c / 64)) (.Vlong (w2l x)) = some m' →
      ArrayAt m' .Mint64 bo (base ofs) (fun k => .Vlong (w2l (NautyVerified.RefineCells.upd w (c / 64) x k))) M →
      Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (aword a) rhs) Q e le m := by
  obtain ⟨o, hl, ho⟩ := lval_aword harr hM hp hc hc' ha hty
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vlong (w2l x)) rfl
  apply wp_assign_eval
  rw [hl, hrhs, hrty]
  simp only [aword, typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode]
  show match Mem.store .Mint64 m bo (Ptrofs.unsigned o) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [ho, hst]
  exact hQ m' hst (by rw [upd_map (fun v : BitVec 64 => (val.Vlong (w2l v)))]; exact harr')

theorem eval_orA {e : env} {le : temp_env} {m : mem} {ofs : ptrofs} {bo : block}
    {w : Nat → BitVec 64} {M : Nat} (harr : ArrayAt m .Mint64 bo (base ofs) (fun k => .Vlong (w2l (w k))) M)
    (hM : M < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (.Ebinop .Oor (aword a) (nvBit a) tulong) =
      some (.Vlong (w2l (w (c / 64) ||| bit c))) := by
  rw [Exec.evalExpr, eval_aword harr hM hp hc hc' ha hty, eval_nvBit hc' ha hty]
  simp only [typeof, cop]
  congr 2
  apply bv64_inj.1
  rw [bv64_or, bv64_w2l, bv64_w2l, bv64_w2l]

theorem eval_andnA {e : env} {le : temp_env} {m : mem} {ofs : ptrofs} {bo : block}
    {w : Nat → BitVec 64} {M : Nat} (harr : ArrayAt m .Mint64 bo (base ofs) (fun k => .Vlong (w2l (w k))) M)
    (hM : M < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (.Ebinop .Oand (aword a) (.Eunop .Onotint (nvBit a) tulong) tulong) =
      some (.Vlong (w2l (w (c / 64) &&& ~~~bit c))) := by
  rw [Exec.evalExpr, eval_aword harr hM hp hc hc' ha hty, Exec.evalExpr, eval_nvBit hc' ha hty]
  simp only [typeof, cop]
  congr 2
  apply bv64_inj.1
  rw [bv64_and, bv64_not, bv64_w2l, bv64_w2l, bv64_w2l]

/-- `if (!NV_IS(active, c)) s1 else s2`. -/
theorem wp_ifNotA {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {ofs : ptrofs}
    {bo : block} {w : Nat → BitVec 64} {M : Nat}
    (harr : ArrayAt m .Mint64 bo (base ofs) (fun k => .Vlong (w2l (w k))) M)
    (hM : M < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) {s1 s2 : statement}
    (h : Wp xi ge f (if NautyVerified.RefineCells.isElt w c then s2 else s1) Q e le m) :
    Wp xi ge f (.Sifthenelse (.Eunop .Onotbool (.Ebinop .One (.Ebinop .Oand (aword a) (nvBit a) tulong)
      (ci 0 tint) tint) tint) s1 s2) Q e le m := by
  have hand : Exec.evalExpr ge e le m (.Ebinop .Oand (aword a) (nvBit a) tulong) =
      some (.Vlong (Int64.and (w2l (w (c / 64))) (w2l (bit c)))) := by
    rw [Exec.evalExpr, eval_aword harr hM hp hc hc' ha hty, eval_nvBit hc' ha hty]
    simp only [typeof, cop]
  apply wp_if_eval
  rw [Exec.evalExpr, Exec.evalExpr, hand]
  simp only [Exec.evalExpr, typeof, cop]
  have e0 : cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 0)) = Int64.zero := rfl
  rw [e0, bv64_eq, bv64_and, bv64_w2l, bv64_w2l, bv64_zero]
  unfold NautyVerified.RefineCells.isElt at h
  by_cases hz : w (c / 64) &&& bit c = 0
  · simp only [hz, decide_true, Bool.not_true, bne_self_eq_false, Bool.false_eq_true, ite_false] at h ⊢
    exact h
  · have hz' : (w (c / 64) &&& bit c != 0) = true := by simpa using hz
    simp only [hz, hz', decide_false, Bool.not_false, ite_true] at h ⊢
    exact h

/-! ## `MASH` -/

theorem signed_ir {i : Nat} (hi : i < 2147483648) :
    intOfZ (Lib.Integers.Int.signed (ir (i : Int))) = i := by
  rw [intOfZ_Int_signed, toInt_ir ⟨by omega, by omega⟩]

theorem mash_lt (l i : Nat) : mash l i < 32768 := by
  unfold mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The machine `MASH` is the model's. -/
theorem mash_eq {l i : Nat} (hl : l < 2 ^ 62) (hi : i < 2147483648) :
    Lib.Integers.Int64.and (Lib.Integers.Int64.add (Lib.Integers.Int64.xor (lr l) (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 27421))))
      (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir (i : Int)))))
      (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32767))) =
      lr (mash l i : Nat) := by
  apply bv64_inj.1
  have h1 : intOfZ (Lib.Integers.Int.signed (ir 27421)) = ((27421 : Nat) : Int) := signed_ir (by decide)
  have h2 : intOfZ (Lib.Integers.Int.signed (ir 32767)) = ((32767 : Nat) : Int) := signed_ir (by decide)
  simp only [bv64_and, bv64_add, bv64_xor, bv64_repr, intOfZ_zOfInt, h1, h2, signed_ir hi,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have hx : l ^^^ 27421 < 2 ^ 62 := Nat.xor_lt_two_pow hl (by decide)
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat, mash]
  rw [Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 27421 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (32767 : Nat) < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show (l ^^^ 27421) + i < 2 ^ 64 by omega)]
  have hb : ((l ^^^ 27421) + i) &&& 32767 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [Nat.mod_eq_of_lt hb]

/-- `longcode = MASH(longcode, a)`. -/
theorem wp_mashI {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {a : expr}
    {l i : Nat} (hl : PTree.get dense.id.longcode le = some (.Vlong (lr l))) (hl2 : l < 2 ^ 62)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir i))) (hty : typeof a = tint)
    (hi : i < 2147483648)
    (hQ : Q.normal E0 e (PTree.set dense.id.longcode (.Vlong (lr (mash l i : Nat))) le) m) :
    Wp xi ge f (mashS a) Q e le m := by
  apply wp_set_eval
  simp only [Exec.evalExpr, ha, hty]
  simp only [hl]
  simp only [typeof, xor_sli', add_sli', and_sli']
  rw [mash_eq hl2 hi]
  exact hQ

end NautyVerified.Proofs.RefineCells
