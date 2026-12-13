import NautyVerified.Logic.Wp
import NautyVerified.Logic.Simp
import NautyVerified.Logic.PtrArith
import NautyVerified.Exec.Cop
import NautyVerified.Proofs.Sparse.RefineSg.C.Temps
import NautyVerified.Proofs.Sparse.Arr

/-!
# Reading and writing `refine_sg_pure`'s arrays

`RefineCells/Base.lean`'s lemmas, for any global environment.

`eval_ix`/`wp_storeI`: `p[a]` for an `int *` temporary `p`; `eval_aword`,
`wp_addA`, `wp_delA`, `eval_isA`: `active[SETWD(c)]` with `NV_BIT(c)`;
`wp_mashI`: `longcode = MASH(longcode, a)`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.Sparse.RefineSg (bit)
open NautyVerified.Proofs.RefineCells (base base_nonneg base_lt I32 W64 w2l bv64_w2l)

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

variable {xi : ExternalCalls} {ge : genv}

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
    (hM : M < 2147483648) (hp : PTree.get sparse.id.«active» le = some (.Vptr bo ofs))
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
    (fun k => g (NautyVerified.Sparse.RefineSg.upd w i x k)) = upd (fun k => g (w k)) i (g x) := by
  funext k
  simp only [NautyVerified.Sparse.RefineSg.upd, upd]
  split <;> rfl

/-- The address `active + SETWD(c)`. -/
theorem lval_aword {e : env} {le : temp_env} {m : mem} {ofs : ptrofs} {bo : block}
    {vals : Nat → val} {M : Nat} (harr : ArrayAt m .Mint64 bo (base ofs) vals M)
    (hM : M < 2147483648) (hp : PTree.get sparse.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    ∃ o, Exec.evalLvalue ge e le m (aword a) = some (bo, o, .Full) ∧
      Ptrofs.unsigned o = elemOfs .Mint64 (base ofs) (c / 64) := by
  refine ⟨_, ?_, addr_word (ge := ge) ofs harr hc hM⟩
  rw [aword, Exec.evalLvalue, Exec.evalExpr, eval_shr6 hc' ha hty]
  simp only [pv, Exec.evalExpr, hp]
  simp only [typeof, cop]

/-- `active[SETWD(c)] = active[SETWD(c)] op NV_BIT-expression`, the new word `x`. -/
theorem wp_storeA {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {ofs : ptrofs}
    {bo : block} {w : Nat → BitVec 64} {M : Nat}
    (harr : ArrayAt m .Mint64 bo (base ofs) (fun k => .Vlong (w2l (w k))) M)
    (hM : M < 2147483648) (hp : PTree.get sparse.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    {rhs : expr} {x : BitVec 64} (hrhs : Exec.evalExpr ge e le m rhs = some (.Vlong (w2l x)))
    (hrty : typeof rhs = tulong)
    (hQ : ∀ m', Mem.store .Mint64 m bo (elemOfs .Mint64 (base ofs) (c / 64)) (.Vlong (w2l x)) = some m' →
      ArrayAt m' .Mint64 bo (base ofs) (fun k => .Vlong (w2l (NautyVerified.Sparse.RefineSg.upd w (c / 64) x k))) M →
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
    (hM : M < 2147483648) (hp : PTree.get sparse.id.«active» le = some (.Vptr bo ofs))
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
    (hM : M < 2147483648) (hp : PTree.get sparse.id.«active» le = some (.Vptr bo ofs))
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
    (hM : M < 2147483648) (hp : PTree.get sparse.id.«active» le = some (.Vptr bo ofs))
    {a : expr} {c : Nat} (hc : c / 64 < M) (hc' : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) {s1 s2 : statement}
    (h : Wp xi ge f (if NautyVerified.Sparse.RefineSg.isElt w c then s2 else s1) Q e le m) :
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
  unfold NautyVerified.Sparse.RefineSg.isElt at h
  by_cases hz : w (c / 64) &&& bit c = 0
  · simp only [hz, decide_true, Bool.not_true, bne_self_eq_false, Bool.false_eq_true, ite_false] at h ⊢
    exact h
  · have hz' : (w (c / 64) &&& bit c != 0) = true := by simpa using hz
    simp only [hz, hz', decide_false, Bool.not_false, ite_true] at h ⊢
    exact h

/-! ## Stores that keep the store

`Sparse.wp_idx_store`, its continuation also given the store itself (for `Agrees`). -/

theorem wp_idx_storeM {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {pe : expr}
    {ty : Cfrontend.Ctypes.type} {chunk : memory_chunk} {bo : block} {ofs : ptrofs}
    {vals : Nat → val} {n : Nat}
    (harr : ArrayAt m chunk bo (intOfZ (Ptrofs.unsigned ofs)) vals n) (hn : n < 2147483648)
    (hp : Exec.evalExpr ge e le m pe = some (.Vptr bo ofs)) (hpty : typeof pe = tptr ty)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value chunk)
    (hsz : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv ty) = csize chunk)
    (a : expr) (c : Nat) (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (rty : Cfrontend.Ctypes.type) (hrty : typeof rhs = rty) (v w : val)
    (hrhs : Exec.evalExpr ge e le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v rty ty m = some w)
    (hw : Val.load_result chunk w = w)
    (hQ : ∀ m', Mem.store chunk m bo (elemOfs chunk (intOfZ (Ptrofs.unsigned ofs)) c) w = some m' →
      ArrayAt m' chunk bo (intOfZ (Ptrofs.unsigned ofs)) (Logic.upd vals c w) n →
      Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (.Ederef (.Ebinop .Oadd pe a (tptr ty)) ty) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc w hw
  have haddr : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv ty)) (Ptrofs.of_ints (ir c)))) =
      elemOfs chunk (intOfZ (Ptrofs.unsigned ofs)) c := by
    apply addr_elem ofs _ chunk hsz rfl (by omega)
    have hf := harr.fits
    have : csize chunk * c ≤ csize chunk * n :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by have := csize_pos chunk; omega)
    omega
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hpty, hrhs, hrty]
  simp only [typeof, cop, hcast, Exec.assignLoc, hmode, Mem.storev]
  rw [haddr, hst]
  exact hQ m' hst harr'

theorem wp_idx_storeM_l {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {pe : expr}
    {ty : Cfrontend.Ctypes.type} {chunk : memory_chunk} {bo : block} {ofs : ptrofs}
    {vals : Nat → val} {n : Nat}
    (harr : ArrayAt m chunk bo (intOfZ (Ptrofs.unsigned ofs)) vals n) (hn : n < 2 ^ 63)
    (hp : Exec.evalExpr ge e le m pe = some (.Vptr bo ofs)) (hpty : typeof pe = tptr ty)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value chunk)
    (hsz : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv ty) = csize chunk)
    (a : expr) (c : Nat) (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vlong (lr c))) (hty : typeof a = tulong)
    (rhs : expr) (rty : Cfrontend.Ctypes.type) (hrty : typeof rhs = rty) (v w : val)
    (hrhs : Exec.evalExpr ge e le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v rty ty m = some w)
    (hw : Val.load_result chunk w = w)
    (hQ : ∀ m', Mem.store chunk m bo (elemOfs chunk (intOfZ (Ptrofs.unsigned ofs)) c) w = some m' →
      ArrayAt m' chunk bo (intOfZ (Ptrofs.unsigned ofs)) (Logic.upd vals c w) n →
      Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (.Ederef (.Ebinop .Oadd pe a (tptr ty)) ty) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc w hw
  have hf := harr.fits
  have hb := harr.base_nonneg
  have hcp := csize_pos chunk
  have : csize chunk * c ≤ csize chunk * n :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have haddr := Sparse.addr_elem_l ofs (Cfrontend.Ctypes.sizeof ge.genv_cenv ty) chunk hsz rfl (i := c)
    (by omega) (by omega)
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hpty, hrhs, hrty]
  simp only [typeof, cop, hcast, Exec.assignLoc, hmode, Mem.storev]
  rw [haddr, hst]
  exact hQ m' hst harr'

/-! ## `MASH` -/

theorem signed_irI {i : Int} (hi : InInt i) : intOfZ (Lib.Integers.Int.signed (ir i)) = i := by
  rw [intOfZ_Int_signed, toInt_ir ⟨hi.1, hi.2⟩]

/-- The machine `MASH` is the model's, for a `long` below `2^63` and an `int`. -/
theorem mash_eq {l : Nat} {i : Int} (hl : l < 2 ^ 63) (hi : InInt i) :
    Lib.Integers.Int64.and (Lib.Integers.Int64.add (Lib.Integers.Int64.xor (lr l)
      (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 27421))))
      (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir i))))
      (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32767))) =
      lr (Sparse.RefineSg.mash l i : Nat) := by
  apply bv64_inj.1
  have h1 : intOfZ (Lib.Integers.Int.signed (ir 27421)) = 27421 := signed_irI (by decide)
  have h2 : intOfZ (Lib.Integers.Int.signed (ir 32767)) = 32767 := signed_irI (by decide)
  simp only [bv64_and, bv64_add, bv64_xor, bv64_repr, intOfZ_zOfInt, h1, h2, signed_irI hi]
  apply BitVec.eq_of_toNat_eq
  have hx : l ^^^ 27421 < 2 ^ 63 := Nat.xor_lt_two_pow hl (by decide)
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofInt, Sparse.RefineSg.mash]
  have e0 : ((l : Int) % ((2 ^ 64 : Nat) : Int)).toNat = l := by omega
  have e1 : ((27421 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 27421 := by decide
  have e2 : ((32767 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 15 - 1 := by decide
  rw [e0, e1, e2, Nat.and_two_pow_sub_one_eq_mod]
  generalize l ^^^ 27421 = X at hx ⊢
  omega

/-- `longcode = MASH(longcode, a)`. -/
theorem wp_mashI {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {a : expr}
    {l : Nat} {i : Int} (hl : PTree.get sparse.id.«longcode» le = some (.Vlong (lr l))) (hl2 : l < 2 ^ 63)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir i))) (hty : typeof a = tint)
    (hi : InInt i)
    (hQ : Q.normal E0 e (PTree.set sparse.id.«longcode» (.Vlong (lr (Sparse.RefineSg.mash l i : Nat))) le) m) :
    Wp xi ge f (mashS a) Q e le m := by
  apply wp_set_eval
  simp only [Exec.evalExpr, ha, hty]
  simp only [hl]
  simp only [typeof, xor_sli', add_sli', and_sli']
  rw [mash_eq hl2 hi]
  exact hQ

theorem mash_lt (l : Nat) (i : Int) : Sparse.RefineSg.mash l i < 32768 := by
  unfold Sparse.RefineSg.mash
  omega

end NautyVerified.Proofs.RefineSg
