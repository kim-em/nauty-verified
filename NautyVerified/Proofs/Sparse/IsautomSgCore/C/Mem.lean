import NautyVerified.Proofs.Sparse.IsautomSgCore.C.Syntax
import NautyVerified.Proofs.Sparse.RefineSg.C.Satisfies

/-!
# `isautom_sg_core`'s memory, against the model's state

`Ctx` fixes the struct's block, the five array regions' blocks and offsets, the read-only
inputs `P` and the entry memory `m0`. `MemOk C m mk` says memory `m` holds the marks `mk`
(each below `2^16`, stored sign-extended as `short`s, `sx`), the read-only arrays `v`, `d`,
`e`, `p` as loads, the struct's `val` writable, and `m` agreeing with `m0` outside the
written regions (`Footprint.Agrees`). `Fix C le`: the temporaries the field loads set.
-/

namespace NautyVerified.Proofs.IsautomSgCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memdata CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.IsautomSgCore (Par St lo)
open NautyVerified.Proofs.RefineCells (base base_nonneg I32 RO toMem fofs fofs_unsigned w2l unch_of inW)
open NautyVerified.Proofs.RefineSg (ROI epOf ep_unsigned)

/-- A 16-bit pattern as the `short` it loads as. -/
def sx (u : Nat) : Int := if u < 32768 then u else (u : Int) - 65536

theorem sx_range (u : Nat) : -32768 ≤ sx u ∧ sx u ≤ 32767 ∨ 65536 ≤ u := by
  unfold sx; split <;> omega

theorem sx_inj {u w : Nat} (hu : u < 65536) (hw : w < 65536) : sx u = sx w ↔ u = w := by
  unfold sx; split <;> split <;> omega

structure Ctx where
  bs : block
  bv : block
  bd : block
  be : block
  bp : block
  bm : block
  ov : ptrofs
  od : ptrofs
  oe : ptrofs
  op : ptrofs
  om : ptrofs
  P : Par
  m0 : mem
  distinct : [bs, bv, bd, be, bp, bm].Pairwise (· ≠ ·)

/-- The regions' locations, as `locate` lists them. -/
def Ctx.locs (C : Ctx) : List Loc :=
  [⟨C.bv, C.ov, 8 * C.P.n, false, true⟩, ⟨C.bd, C.od, 4 * C.P.n, false, false⟩,
   ⟨C.be, C.oe, 4 * C.P.elen, false, false⟩, ⟨C.bp, C.op, 4 * C.P.n, false, false⟩,
   ⟨C.bm, C.om, 2 * C.P.marksz, true, false⟩, ⟨C.bs, fofs 56, 4, true, false⟩]

/-- `v`'s entries as words. -/
abbrev vWords (P : Par) : Nat → BitVec 64 := fun i => BitVec.ofNat 64 (P.v i)

/-- The marks as `short` values. -/
abbrev mVals (mk : Nat → Nat) : Nat → val := I32 fun i => sx (mk i)

/-- Memory `m` holds the marks `mk`. -/
structure MemOk (C : Ctx) (m : mem) (mk : Nat → Nat) : Prop where
  agrees : Agrees C.m0 C.locs m
  v : RO m C.bv (base C.ov) (vWords C.P) C.P.n
  d : ROI m C.bd (base C.od) C.P.d C.P.n
  e : ROI m C.be (base C.oe) C.P.e C.P.elen
  p : ROI m C.bp (base C.op) C.P.p C.P.n
  mark : ArrayAt m .Mint16signed C.bm (base C.om) (mVals mk) C.P.marksz
  small : ∀ i, mk i < 65536
  valW : Mem.valid_access m .Mint32 C.bs (zOfInt 56) .Writable

/-- The read-only inputs' ranges, besides `Dom`. -/
structure Dims (P : Par) : Prop where
  dom : Sparse.IsautomSgCore.Dom P
  v : ∀ k, P.v k < 2 ^ 64
  d : ∀ k, InInt (P.d k)
  e : ∀ k, InInt (P.e k)
  p : ∀ k, InInt (P.p k)
  dg : InInt P.digraph

/-- The temporaries the field loads set. -/
structure Fix (C : Ctx) (le : temp_env) : Prop where
  a : PTree.get sparse.id.«a» le = some (.Vptr C.bs Ptrofs.zero)
  v : PTree.get sparse.id.«v» le = some (.Vptr C.bv C.ov)
  d : PTree.get sparse.id.«d» le = some (.Vptr C.bd C.od)
  e : PTree.get sparse.id.«e» le = some (.Vptr C.be C.oe)
  p : PTree.get sparse.id.«p» le = some (.Vptr C.bp C.op)
  mark : PTree.get sparse.id.«mark» le = some (.Vptr C.bm C.om)
  marksz : PTree.get sparse.id.«marksz» le = some (.Vlong (lr C.P.marksz))
  digraph : PTree.get sparse.id.«digraph» le = some (.Vint (ir C.P.digraph))
  n : PTree.get sparse.id.«n» le = some (.Vint (ir C.P.n))

/-- The temporaries `Fix` reads. -/
abbrev fixIds : List ident :=
  [sparse.id.«a», sparse.id.«v», sparse.id.«d», sparse.id.«e», sparse.id.«p», sparse.id.«mark»,
   sparse.id.«marksz», sparse.id.«digraph», sparse.id.«n»]

/-- `le'` is `le` except at `xs`. -/
abbrev Frame := NautyVerified.Proofs.RefineCells.Frame

theorem Fix.frame {C : Ctx} {le le' : temp_env} (h : Fix C le) {xs : List ident}
    (hf : Frame xs le le') (hxs : ∀ z ∈ fixIds, z ∉ xs := by decide) : Fix C le' := by
  have g := fun z (hz : z ∈ fixIds) => hf z (hxs z hz)
  exact ⟨(g _ (by simp)).trans h.a, (g _ (by simp)).trans h.v, (g _ (by simp)).trans h.d,
    (g _ (by simp)).trans h.e, (g _ (by simp)).trans h.p, (g _ (by simp)).trans h.mark,
    (g _ (by simp)).trans h.marksz, (g _ (by simp)).trans h.digraph, (g _ (by simp)).trans h.n⟩

section
variable {C : Ctx}

theorem Ctx.ne (C : Ctx) {i j : Nat} (hij : i < j) (hj : j < 6) :
    [C.bs, C.bv, C.bd, C.be, C.bp, C.bm][i]'(by simp; omega) ≠
      [C.bs, C.bv, C.bd, C.be, C.bp, C.bm][j]'(by simp; omega) :=
  List.pairwise_iff_getElem.mp C.distinct i j _ _ hij

theorem bm_ne_bv : C.bm ≠ C.bv := (C.ne (i := 1) (j := 5) (by decide) (by decide)).symm
theorem bm_ne_bd : C.bm ≠ C.bd := (C.ne (i := 2) (j := 5) (by decide) (by decide)).symm
theorem bm_ne_be : C.bm ≠ C.be := (C.ne (i := 3) (j := 5) (by decide) (by decide)).symm
theorem bm_ne_bp : C.bm ≠ C.bp := (C.ne (i := 4) (j := 5) (by decide) (by decide)).symm
theorem bm_ne_bs : C.bm ≠ C.bs := (C.ne (i := 0) (j := 5) (by decide) (by decide)).symm
theorem bs_ne_bv : C.bs ≠ C.bv := C.ne (i := 0) (j := 1) (by decide) (by decide)
theorem bs_ne_bd : C.bs ≠ C.bd := C.ne (i := 0) (j := 2) (by decide) (by decide)
theorem bs_ne_be : C.bs ≠ C.be := C.ne (i := 0) (j := 3) (by decide) (by decide)
theorem bs_ne_bp : C.bs ≠ C.bp := C.ne (i := 0) (j := 4) (by decide) (by decide)

/-- A store of a mark updates `MemOk`. -/
theorem MemOk.setMark {m m' : mem} {mk : Nat → Nat} (h : MemOk C m mk) {c : Nat}
    (hc : c < C.P.marksz) {u : Nat} (hu : u < 65536)
    (hst : Mem.store .Mint16signed m C.bm (elemOfs .Mint16signed (base C.om) c) (.Vint (ir (sx u))) = some m')
    (harr : ArrayAt m' .Mint16signed C.bm (base C.om) (upd (mVals mk) c (.Vint (ir (sx u)))) C.P.marksz) :
    MemOk C m' (Sparse.RefineSg.upd mk c u) := by
  have hu' := unch_of hst
  refine ⟨?_, ⟨h.v.base_nonneg, h.v.fits, fun k hk => by rw [hu'.load _ _ _ bm_ne_bv.symm]; exact h.v.load k hk⟩,
    h.d.unch hu' bm_ne_bd.symm, h.e.unch hu' bm_ne_be.symm, h.p.unch hu' bm_ne_bp.symm,
    harr.congr fun i _ => ?_, fun i => ?_, hu'.access _ _ _ _ bm_ne_bs.symm h.valW⟩
  · refine h.agrees.store hst (inW (l := ⟨C.bm, C.om, 2 * C.P.marksz, true, false⟩)
      (by simp [Ctx.locs]) rfl ?_ ?_)
    · have c2 : csize .Mint16signed = 2 := rfl
      dsimp only; unfold base; rw [c2]; omega
    · have c2 : csize .Mint16signed = 2 := rfl
      have s2 : size_chunk_nat .Mint16signed = 2 := rfl
      dsimp only; unfold base; rw [c2, s2]; push_cast; omega
  · by_cases hic : i = c
    · subst hic; simp [upd, Sparse.RefineSg.upd, mVals]
    · simp [upd, Sparse.RefineSg.upd, mVals, hic]
  · simp only [Sparse.RefineSg.upd]; split
    · exact hu
    · exact h.small i

/-- `MemOk` for marks that agree below `marksz`. -/
theorem MemOk.congr {m : mem} {mk mk' : Nat → Nat} (h : MemOk C m mk)
    (he : ∀ i < C.P.marksz, mk i = mk' i) (hs : ∀ i, mk' i < 65536) : MemOk C m mk' :=
  { h with mark := h.mark.congr fun i hi => by simp only [mVals, RefineCells.I32, he i hi], small := hs }

end

/-! ## Expressions -/

variable {ge : genv}

/-- `q[x]` for a read-only `int` array and any `int` index expression. -/
theorem eval_ixE {e : env} {le : temp_env} {m : mem} {b : block} {ofs : ptrofs} {f : Nat → Int}
    {K : Nat} (hR : ROI m b (base ofs) f K) {q : ident}
    (hq : PTree.get q le = some (.Vptr b ofs)) {a : expr} {c : Nat} (hc : c < K) (hc31 : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (ix q a) = some (.Vint (ir (f c))) := by
  have hf := hR.fits
  have hb := hR.base_nonneg
  simp only [ix, Exec.evalExpr, hq, ha]
  rw [hty]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  show Mem.loadv .Mint32 m (.Vptr b _) = _
  simp only [Mem.loadv]
  rw [addr_elem ofs (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) .Mint32 rfl rfl (i := c) (by omega) (by
    have : csize .Mint32 = 4 := by decide
    rw [this]; unfold base at hf; omega)]
  exact hR.load c hc

/-- `mark[x]` for any `int` index expression. -/
theorem eval_mx {e : env} {le : temp_env} {m : mem} {b : block} {ofs : ptrofs} {vals : Nat → val}
    {N : Nat} (harr : ArrayAt m .Mint16signed b (base ofs) vals N)
    (hp : PTree.get sparse.id.«mark» le = some (.Vptr b ofs)) {a : expr} {c : Nat} (hc : c < N)
    (hc31 : c < 2147483648) (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (mx a) = some (vals c) := by
  simp only [mx, Exec.evalExpr, hp, ha]
  rw [hty]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  exact load_array harr hc (RefineSg.addr_short harr hc hc31)

/-- `v[x]`. -/
theorem eval_vx {e : env} {le : temp_env} {m : mem} {C : Ctx} {mk : Nat → Nat} (hF : Fix C le)
    (hM : MemOk C m mk) (hD : Dims C.P) {y : ident} {x : Nat} (hx : x < C.P.n)
    (hy : PTree.get y le = some (.Vint (ir x))) :
    Exec.evalExpr ge e le m (vx (tv y)) = some (.Vlong (lr (C.P.v x))) := by
  have hn : C.P.n < 2147483648 := hD.dom.n_lt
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

/-- `e + x`, for an `unsigned long` temporary `x` holding `X`. -/
theorem eval_wpInit {e : env} {le : temp_env} {m : mem} {C : Ctx} (hF : Fix C le) {x : ident} {X : Nat}
    (hx : PTree.get x le = some (.Vlong (lr X))) :
    Exec.evalExpr ge e le m (.Ebinop .Oadd (.Etempvar sparse.id.«e» (tptr tint)) (.Etempvar x tulong) (tptr tint)) =
      some (.Vptr C.be (epOf C.oe X)) := by
  simp only [Exec.evalExpr, hF.e, hx, typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) = 4 := rfl
  simp only [epOf, bvp_add, bvp_mul, bvp_repr, bvp_of_int64, bv64_repr, intOfZ_zOfInt, hs]
  rw [BitVec.ofInt_mul]

/-- `*wp`. -/
theorem eval_wat {e : env} {le : temp_env} {m : mem} {C : Ctx} {mk : Nat → Nat} (hM : MemOk C m mk)
    {q : Nat} (hq : q < C.P.elen)
    (hwp : PTree.get sparse.id.«wp» le = some (.Vptr C.be (epOf C.oe q))) :
    Exec.evalExpr ge e le m wat = some (.Vint (ir (C.P.e q))) := by
  have hf := hM.e.fits
  have hb := hM.e.base_nonneg
  simp only [Exec.evalExpr, hwp, Exec.derefLoc, Cfrontend.Ctypes.access_mode, typeof]
  show Mem.loadv .Mint32 m (.Vptr C.be (epOf C.oe q)) = _
  simp only [Mem.loadv]
  rw [ep_unsigned C.oe (by unfold base at hf hb; omega)]
  exact hM.e.load q hq

/-- `wp + 1`. -/
theorem eval_wpInc {e : env} {le : temp_env} {m : mem} {C : Ctx} {q : Nat}
    (hwp : PTree.get sparse.id.«wp» le = some (.Vptr C.be (epOf C.oe q))) :
    Exec.evalExpr ge e le m (.Ebinop .Oadd (.Etempvar sparse.id.«wp» (tptr tint)) (ci 1 tint) (tptr tint)) =
      some (.Vptr C.be (epOf C.oe (q + 1))) := by
  simp only [Exec.evalExpr, hwp, typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) = 4 := rfl
  simp only [epOf, bvp_add, bvp_mul, bvp_repr, bvp_of_ints, intOfZ_zOfInt, hs,
    toInt_ir (a := 1) ⟨by decide, by decide⟩]
  rw [show (4 * ((q + 1 : Nat) : Int)) = 4 * (q : Int) + 4 * 1 by omega,
    BitVec.ofInt_add, BitVec.ofInt_mul 4 1, BitVec.add_assoc]

/-! ## `(short)val` -/

theorem sx_lo (x : Int) (hx : InInt x) :
    Lib.Integers.Int.sign_ext (zOfInt 16) (ir x) = ir (sx (lo x)) := by
  have h := CompCert4Lean.Lib.Integers.Int.sign_ext_shr_shl_proof (zOfInt 16) (ir x)
    ⟨show (0 : _root_.Int) < intOfZ (zOfInt 16) by decide,
     show intOfZ (zOfInt 16) ≤ 32 by decide⟩
  simp only at h
  rw [h]
  change Lib.Integers.Int.shr (Lib.Integers.Int.shl (ir x) (ir 16)) (ir 16) = _
  have hlo : lo x < 65536 := by unfold lo; omega
  have hs : Lib.Integers.Int.shl (ir x) (ir 16) = ir (sx (lo x) * 65536) := by
    apply bv32_inj.1
    rw [bv32_shl, toNat_ir (by omega) (by omega), bv32_ir, bv32_ir]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
      show Int.toNat 16 = 16 from rfl, Nat.reducePow]
    unfold sx lo at *
    split <;> omega
  rw [hs]
  have := ir_shr (a := sx (lo x) * 65536) 16
    (by unfold sx; split <;> constructor <;> omega) (by decide)
  exact this.trans (by congr 1; unfold sx; split <;> omega)

theorem sx_sx (u : Nat) (hu : u < 65536) :
    Lib.Integers.Int.sign_ext (zOfInt 16) (ir (sx u)) = ir (sx u) := by
  have := sx_lo (sx u) (by unfold sx; split <;> constructor <;> omega)
  rw [this]
  congr 2
  unfold lo sx; split <;> omega

end NautyVerified.Proofs.IsautomSgCore
