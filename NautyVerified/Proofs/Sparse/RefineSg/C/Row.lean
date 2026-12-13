import NautyVerified.Proofs.Sparse.RefineSg.C.Select
import NautyVerified.Proofs.Search.Ops

/-!
# The row pointer

`ep = e + v[x]` (`eval_setEp`), `*ep` (`eval_ep`) and `ep + 1` (`eval_epInc`), with
`ep` at `epOf C.oe p` for the `p`th entry of `e` (as `Bestcell/Count.lean`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base w2l)

variable {xi : ExternalCalls} {ge : genv}

section Cop
variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
variable (ce : composite_env) (m : mem) (a b : attr) (x y : Lib.Integers.int)

/-- `short != int`. -/
@[simp] theorem ne_si : Cfrontend.Cop.sem_binary_operation ce .One (.Vint x) (Tint .I16 .Signed a)
    (.Vint y) (Tint .I32 .Signed b) m = some (Val.of_bool (!(Lib.Integers.Int.eq x y))) := rfl

end Cop

/-- The address of `e[p]`. -/
def epOf (eo : ptrofs) (p : Nat) : ptrofs := Ptrofs.add eo (Ptrofs.repr (zOfInt (4 * p)))

theorem ep_unsigned (eo : ptrofs) {p : Nat} (h : intOfZ (Ptrofs.unsigned eo) + 4 * p < 2 ^ 64) :
    Ptrofs.unsigned (epOf eo p) = elemOfs .Mint32 (intOfZ (Ptrofs.unsigned eo)) p := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, elemOfs, intOfZ_zOfInt]
  simp only [epOf, bvp_add, bvp_repr, intOfZ_zOfInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hb : ((bvp eo).toNat : Int) = intOfZ (Ptrofs.unsigned eo) := by
    rw [intOfZ_Ptrofs_unsigned]
  have h4 : ((4 * (p : Int)) % ((2 ^ 64 : Nat) : Int)).toNat = 4 * p := by omega
  rw [h4]
  have hlt : (bvp eo).toNat + 4 * p < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hc4 : csize .Mint32 = 4 := by decide
  rw [hc4]
  omega

/-- `*ep`. -/
theorem eval_ep {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hM : MemOk C m s)
    {p : Nat} (hp : p < C.P.elen)
    (hep : PTree.get sparse.id.«ep» le = some (.Vptr C.be (epOf C.oe p))) :
    Exec.evalExpr ge e le m (.Ederef (pi sparse.id.«ep») tint) = some (.Vint (ir (C.P.e p))) := by
  have hf := hM.e.fits
  have hb := hM.e.base_nonneg
  simp only [Exec.evalExpr, hep, Exec.derefLoc, Cfrontend.Ctypes.access_mode, typeof]
  show Mem.loadv .Mint32 m (.Vptr C.be (epOf C.oe p)) = _
  simp only [Mem.loadv]
  rw [ep_unsigned C.oe (by unfold base at hf hb; omega)]
  exact hM.e.load p hp

/-- `ep + 1`. -/
theorem eval_epInc {e : env} {le : temp_env} {m : mem} {C : Ctx} {p : Nat}
    (hep : PTree.get sparse.id.«ep» le = some (.Vptr C.be (epOf C.oe p))) :
    Exec.evalExpr ge e le m (.Ebinop .Oadd (pi sparse.id.«ep») (ci 1 tint) (tptr tint)) =
      some (.Vptr C.be (epOf C.oe (p + 1))) := by
  simp only [Exec.evalExpr, hep, typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) = 4 := rfl
  simp only [epOf, bvp_add, bvp_mul, bvp_repr, bvp_of_ints, intOfZ_zOfInt, hs,
    toInt_ir (a := 1) ⟨by decide, by decide⟩]
  rw [show (4 * ((p + 1 : Nat) : Int)) = 4 * (p : Int) + 4 * 1 by omega,
    BitVec.ofInt_add, BitVec.ofInt_mul 4 1, BitVec.add_assoc]

/-- `v[x]`. -/
theorem eval_vx {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) {y : ident} {x : Nat} (hx : x < C.P.n)
    (hy : PTree.get y le = some (.Vint (ir x))) :
    Exec.evalExpr ge e le m (wx sparse.id.«v» (tv y)) = some (.Vlong (lr (C.P.v x))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hf := hM.v.fits
  have hb := hM.v.base_nonneg
  simp only [Exec.evalExpr, hF.v, hy, typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  show Mem.loadv .Mint64 m (.Vptr C.bv _) = _
  simp only [Mem.loadv]
  rw [addr_elem C.ov (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong) .Mint64 rfl rfl (i := x) (by omega) (by
    have : csize .Mint64 = 8 := by decide
    rw [this]; unfold base at hf; omega)]
  rw [hM.v.load x hx]
  congr 2
  have hv := hD.v x
  simp only [w2l, vWords, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, lr]

/-- `ep = e + v[x]`. -/
theorem eval_setEp {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) {y : ident} {x : Nat} (hx : x < C.P.n)
    (hy : PTree.get y le = some (.Vint (ir x))) :
    Exec.evalExpr ge e le m (.Ebinop .Oadd (pi sparse.id.«e») (wx sparse.id.«v» (tv y)) (tptr tint)) =
      some (.Vptr C.be (epOf C.oe (C.P.v x))) := by
  rw [Exec.evalExpr, eval_vx hF hM hD hx hy]
  simp only [Exec.evalExpr, hF.e, typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) = 4 := rfl
  simp only [epOf, bvp_add, bvp_mul, bvp_repr, bvp_of_int64, bv64_repr, intOfZ_zOfInt, hs]
  rw [BitVec.ofInt_mul]

/-! ## `short` marks, indexed by an `int` -/

theorem addr_short {m : mem} {b : block} {ofs : ptrofs} {vals : Nat → val} {N : Nat}
    (harr : ArrayAt m .Mint16signed b (base ofs) vals N) {c : Nat} (hc : c < N)
    (hc31 : c < 2147483648) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tshort)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint16signed (base ofs) c := by
  apply addr_elem ofs _ .Mint16signed rfl rfl (by omega)
  have hf := harr.fits
  have h2 : csize .Mint16signed = 2 := rfl
  rw [h2] at hf ⊢
  unfold base at hf
  omega

/-- `vm[k]`. -/
theorem eval_sx {e : env} {le : temp_env} {m : mem} {b : block} {ofs : ptrofs} {vals : Nat → val}
    {N : Nat} (harr : ArrayAt m .Mint16signed b (base ofs) vals N) {p y : ident}
    (hp : PTree.get p le = some (.Vptr b ofs)) {c : Nat} (hc : c < N) (hc31 : c < 2147483648)
    (hy : PTree.get y le = some (.Vint (ir c))) :
    Exec.evalExpr ge e le m (sx p (tv y)) = some (vals c) := by
  simp only [sx, Exec.evalExpr, hp, hy, typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  exact load_array harr hc (addr_short harr hc hc31)

/-- `vm[k] = x` for a `short`-range `x`. -/
theorem wp_sxStore {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {b : block}
    {ofs : ptrofs} {vals : Nat → val} {N : Nat} (harr : ArrayAt m .Mint16signed b (base ofs) vals N)
    {p y : ident} (hp : PTree.get p le = some (.Vptr b ofs)) {c : Nat} (hc : c < N)
    (hc31 : c < 2147483648) (hy : PTree.get y le = some (.Vint (ir c)))
    {rhs : expr} {x : Int} (hx0 : 0 ≤ x) (hx : x < 32768)
    (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', Mem.store .Mint16signed m b (elemOfs .Mint16signed (base ofs) c) (.Vint (ir x)) = some m' →
      ArrayAt m' .Mint16signed b (base ofs) (Logic.upd vals c (.Vint (ir x))) N → Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (sx p (tv y)) rhs) Q e le m := by
  have hsx := NautyVerified.Proofs.Search.sign_ext16_ir hx0 hx
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir x)) (congrArg val.Vint hsx)
  apply wp_assign_eval
  simp only [sx, Exec.evalLvalue, Exec.evalExpr, hp, hy, hrhs, hrty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode,
    NautyVerified.Proofs.Search.cast_is, hsx]
  show match Mem.store .Mint16signed m b (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [addr_short harr hc hc31, hst]
  exact hQ m' hst harr'

/-- `p[a]` for a read-only `int` array. -/
theorem eval_ixR {e : env} {le : temp_env} {m : mem} {b : block} {ofs : ptrofs} {f : Nat → Int}
    {K : Nat} (hR : ROI m b (base ofs) f K) {p y : ident}
    (hp : PTree.get p le = some (.Vptr b ofs)) {c : Nat} (hc : c < K) (hc31 : c < 2147483648)
    (hy : PTree.get y le = some (.Vint (ir c))) :
    Exec.evalExpr ge e le m (ix p (tv y)) = some (.Vint (ir (f c))) := by
  have hf := hR.fits
  have hb := hR.base_nonneg
  simp only [ix, pi, Exec.evalExpr, hp, hy, typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  show Mem.loadv .Mint32 m (.Vptr b _) = _
  simp only [Mem.loadv]
  rw [addr_elem ofs (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) .Mint32 rfl rfl (i := c) (by omega) (by
    have : csize .Mint32 = 4 := by decide
    rw [this]; unfold base at hf; omega)]
  exact hR.load c hc

end NautyVerified.Proofs.RefineSg
