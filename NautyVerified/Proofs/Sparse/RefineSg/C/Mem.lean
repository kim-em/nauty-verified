import NautyVerified.Proofs.Sparse.RefineSg.C.Syntax
import NautyVerified.Proofs.RefineCells.Entry

/-!
# `refine_sg_pure`'s memory, against the model's state

`Ctx` fixes the struct's block, the twelve array regions' blocks and offsets, the read-only
inputs `P` and the entry memory `m0`. `MemOk C m s` says memory `m` holds the model state
`s`: each written `int`/`short` region as an `ArrayAt` of `s`'s values, `active` as an
`ArrayAt` of words with its bytes, `v`, `d`, `e` as loads, the struct's `stk` as an
`ArrayAt`, its `numcells`/`mv1`/`mv2` writable and its `bm` holding its entry bytes, and `m` agreeing with `m0` outside the
written regions (`Footprint.Agrees`). The `set*` lemmas turn a store into one region into
the model's update.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (base I32 W64 RO toMem unch_of inW actB_store upd_I32 fofs w2l bv64_w2l encode_long)

/-- A read-only `int` array: its loads. -/
structure ROI (m : mem) (b : block) (base : Int) (f : Nat → Int) (K : Nat) : Prop where
  base_nonneg : 0 ≤ base
  fits : base + 4 * K < 2 ^ 64
  load : ∀ i < K, Mem.load .Mint32 m b (elemOfs .Mint32 base i) = some (.Vint (ir (f i)))

theorem ROI.unch {m m' : mem} {S : block → Prop} (hu : Unch m m' S) {b : block} {base : Int}
    {f : Nat → Int} {K : Nat} (h : ROI m b base f K) (hb : ¬ S b) : ROI m' b base f K :=
  ⟨h.base_nonneg, h.fits, fun i hi => by rw [hu.load _ _ _ hb]; exact h.load i hi⟩


structure Ctx where

  bs : block
  blab : block
  bptn : block
  bas : block
  bv : block
  bd : block
  be : block
  bcst : block
  bact : block
  bhits : block
  bhcl : block
  bvm1 : block
  bvm2 : block
  olab : ptrofs
  optn : ptrofs
  oas : ptrofs
  ov : ptrofs
  od : ptrofs
  oe : ptrofs
  ocst : ptrofs
  oact : ptrofs
  ohits : ptrofs
  ohcl : ptrofs
  ovm1 : ptrofs
  ovm2 : ptrofs
  P : Par
  m0 : mem
  distinct : [bs, blab, bptn, bas, bv, bd, be, bcst, bact, bhits, bhcl, bvm1, bvm2].Pairwise (· ≠ ·)

/-- The struct's written tail (`numcells`, `mv1`, `mv2`, `stk`, `bm`) at offset 148. -/
abbrev otail : ptrofs := fofs 148

/-- The regions' locations, as `locate` lists them. -/
def Ctx.locs (C : Ctx) : List Loc :=
  [⟨C.blab, C.olab, 4 * C.P.n, true, false⟩, ⟨C.bptn, C.optn, 4 * C.P.n, true, false⟩,
   ⟨C.bas, C.oas, 8 * C.P.m, true, true⟩, ⟨C.bv, C.ov, 8 * C.P.n, false, true⟩,
   ⟨C.bd, C.od, 4 * C.P.n, false, false⟩, ⟨C.be, C.oe, 4 * C.P.elen, false, false⟩,
   ⟨C.bcst, C.ocst, 4 * C.P.n, true, false⟩, ⟨C.bact, C.oact, 4 * C.P.n, true, false⟩,
   ⟨C.bhits, C.ohits, 4 * C.P.n, true, false⟩, ⟨C.bhcl, C.ohcl, 4 * C.P.n, true, false⟩,
   ⟨C.bvm1, C.ovm1, 2 * C.P.vm1sz, true, false⟩, ⟨C.bvm2, C.ovm2, 2 * C.P.vm2sz, true, false⟩,
   ⟨C.bs, otail, 12 + 4 * 80 + 8 * 64, true, false⟩]

/-- `v`'s entries as words. -/
abbrev vWords (P : Par) : Nat → BitVec 64 := fun i => BitVec.ofNat 64 (P.v i)

/-- Memory `m` holds the model state `s`. -/
structure MemOk (C : Ctx) (m : mem) (s : St) : Prop where
  agrees : Agrees C.m0 C.locs m
  lab : ArrayAt m .Mint32 C.blab (base C.olab) (I32 s.lab) C.P.n
  ptn : ArrayAt m .Mint32 C.bptn (base C.optn) (I32 s.ptn) C.P.n
  as : ArrayAt m .Mint64 C.bas (base C.oas) (W64 s.active) C.P.m
  asB : ∀ k < C.P.m, Mem.loadbytes m C.bas (elemOfs .Mint64 (base C.oas) k) (zOfInt 8) =
    some (toMem (RefineCells.leBytes 8 (s.active k).toNat))
  v : RO m C.bv (base C.ov) (vWords C.P) C.P.n
  d : ROI m C.bd (base C.od) C.P.d C.P.n
  e : ROI m C.be (base C.oe) C.P.e C.P.elen
  cst : ArrayAt m .Mint32 C.bcst (base C.ocst) (I32 s.cst) C.P.n
  aq : ArrayAt m .Mint32 C.bact (base C.oact) (I32 s.act) C.P.n
  hits : ArrayAt m .Mint32 C.bhits (base C.ohits) (I32 s.hits) C.P.n
  hcl : ArrayAt m .Mint32 C.bhcl (base C.ohcl) (I32 s.hcl) C.P.n
  vm1 : ArrayAt m .Mint16signed C.bvm1 (base C.ovm1) (I32 s.vm1) C.P.vm1sz
  vm2 : ArrayAt m .Mint16signed C.bvm2 (base C.ovm2) (I32 s.vm2) C.P.vm2sz
  stk : ArrayAt m .Mint32 C.bs 160 (I32 s.stk) 80
  tail : ∀ o ∈ [148, 152, 156], Mem.valid_access m .Mint32 C.bs (zOfInt o) .Writable
  /-- The struct's `bm` (bytes 480 to 992), which the C does not touch, holds its entry bytes. -/
  bm : Mem.loadbytes m C.bs (zOfInt 480) (zOfInt 512) = Mem.loadbytes C.m0 C.bs (zOfInt 480) (zOfInt 512)

theorem ArrayAt.unch' {m m' : mem} {S : block → Prop} (hu : Unch m m' S) {chunk : memory_chunk}
    {b : block} {base : Int} {vals : Nat → val} {n : Nat} (h : ArrayAt m chunk b base vals n)
    (hb : ¬ S b) : ArrayAt m' chunk b base vals n := h.unch hu hb

theorem upd_I32' (f : Nat → Int) (c : Nat) (x : Int) :
    Logic.upd (I32 f) c (.Vint (ir x)) = I32 (Sparse.RefineSg.upd f c x) := by
  funext j
  simp only [Logic.upd, Sparse.RefineSg.upd, RefineCells.I32]
  split <;> rfl

section
variable {C : Ctx}

theorem Ctx.ne (C : Ctx) {i j : Nat} (hij : i < j) (hj : j < 13) :
    [C.bs, C.blab, C.bptn, C.bas, C.bv, C.bd, C.be, C.bcst, C.bact, C.bhits, C.bhcl, C.bvm1, C.bvm2][i]'(by simp; omega) ≠
      [C.bs, C.blab, C.bptn, C.bas, C.bv, C.bd, C.be, C.bcst, C.bact, C.bhits, C.bhcl, C.bvm1, C.bvm2][j]'(by simp; omega) :=
  List.pairwise_iff_getElem.mp C.distinct i j _ _ hij

set_option hygiene false in
/-- Two of the context's blocks differ. -/
macro "bne" : tactic => `(tactic| first
  | exact C.ne (i := 0) (j := 1) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 1) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 2) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 2) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 3) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 3) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 4) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 4) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 5) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 5) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 6) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 6) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 0) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 0) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 2) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 2) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 3) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 3) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 4) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 4) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 5) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 5) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 6) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 6) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 1) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 1) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 3) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 3) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 4) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 4) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 5) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 5) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 6) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 6) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 2) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 2) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 4) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 4) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 5) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 5) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 6) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 6) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 3) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 3) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 4) (j := 5) (by decide) (by decide)
  | exact (C.ne (i := 4) (j := 5) (by decide) (by decide)).symm
  | exact C.ne (i := 4) (j := 6) (by decide) (by decide)
  | exact (C.ne (i := 4) (j := 6) (by decide) (by decide)).symm
  | exact C.ne (i := 4) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 4) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 4) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 4) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 4) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 4) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 4) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 4) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 4) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 4) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 4) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 4) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 6) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 6) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 7) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 7) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 7) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 7) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 7) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 7) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 7) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 7) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 7) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 7) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 8) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 8) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 8) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 8) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 8) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 8) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 8) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 8) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 9) (j := 10) (by decide) (by decide)
  | exact (C.ne (i := 9) (j := 10) (by decide) (by decide)).symm
  | exact C.ne (i := 9) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 9) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 9) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 9) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 10) (j := 11) (by decide) (by decide)
  | exact (C.ne (i := 10) (j := 11) (by decide) (by decide)).symm
  | exact C.ne (i := 10) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 10) (j := 12) (by decide) (by decide)).symm
  | exact C.ne (i := 11) (j := 12) (by decide) (by decide)
  | exact (C.ne (i := 11) (j := 12) (by decide) (by decide)).symm)

theorem agrees_store {m m' : mem} {l : Loc} (hl : l ∈ C.locs) (hw : l.writes = true)
    (h : Agrees C.m0 C.locs m) {chunk : memory_chunk} {c len : Nat} {v : val}
    (hst : Mem.store chunk m l.b (elemOfs chunk (base l.ofs) c) v = some m')
    (hlen : l.len = (size_chunk_nat chunk) * len) (hsz : csize chunk = size_chunk_nat chunk)
    (hc : c < len) : Agrees C.m0 C.locs m' := by
  refine h.store hst (inW hl hw ?_ ?_)
  · have := Int.mul_nonneg (Int.natCast_nonneg (size_chunk_nat chunk)) (Int.natCast_nonneg c)
    rw [hsz]; unfold base; omega
  · rw [hlen, hsz]
    have : (c : Int) + 1 ≤ len := by omega
    have := Int.mul_le_mul_of_nonneg_left this (Int.natCast_nonneg (size_chunk_nat chunk))
    push_cast
    rw [Int.mul_add, Int.mul_one] at this
    unfold base; omega

theorem tail_store {m m' : mem} (h : ∀ o ∈ [148, 152, 156], Mem.valid_access m .Mint32 C.bs (zOfInt o) .Writable)
    {chunk : memory_chunk} {b : block} {o : Z} {v : val} (hst : Mem.store chunk m b o v = some m') :
    ∀ o ∈ [148, 152, 156], Mem.valid_access m' .Mint32 C.bs (zOfInt o) .Writable :=
  fun o ho => Mem.store_valid_access_1 _ _ _ _ _ _ hst _ _ _ _ (h o ho)

/-- A store into another block, or below offset 480 of the struct's, keeps `bm`. -/
theorem bm_store {m m' : mem}
    (h : Mem.loadbytes m C.bs (zOfInt 480) (zOfInt 512) = Mem.loadbytes C.m0 C.bs (zOfInt 480) (zOfInt 512))
    {chunk : memory_chunk} {b : block} {o : Z} {v : val} (hst : Mem.store chunk m b o v = some m')
    (hb : C.bs ≠ b ∨ intOfZ o + size_chunk_nat chunk ≤ 480) :
    Mem.loadbytes m' C.bs (zOfInt 480) (zOfInt 512) = Mem.loadbytes C.m0 C.bs (zOfInt 480) (zOfInt 512) := by
  rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ ?_]
  · exact h
  rcases hb with hb | hb
  · exact .inl hb
  · right; right; right
    show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
    have e : intOfZ (size_chunk chunk) = (size_chunk_nat chunk : Int) := by cases chunk <;> rfl
    simp only [intOfZ_add, intOfZ_zOfInt, e]; omega

theorem MemOk.setLab {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.blab (elemOfs .Mint32 (base C.olab) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.blab (base C.olab) (Logic.upd (I32 s.lab) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with lab := Sparse.RefineSg.upd s.lab c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.blab, C.olab, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl h.agrees hst rfl rfl hc,
    upd_I32' s.lab c x ▸ harr, h.ptn.unch hu (by bne), h.as.unch hu (by bne), actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), h.hits.unch hu (by bne), h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), h.vm2.unch hu (by bne), h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

theorem MemOk.setPtn {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bptn (elemOfs .Mint32 (base C.optn) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bptn (base C.optn) (Logic.upd (I32 s.ptn) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with ptn := Sparse.RefineSg.upd s.ptn c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bptn, C.optn, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), upd_I32' s.ptn c x ▸ harr, h.as.unch hu (by bne), actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), h.hits.unch hu (by bne), h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), h.vm2.unch hu (by bne), h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

theorem MemOk.setCst {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bcst (elemOfs .Mint32 (base C.ocst) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bcst (base C.ocst) (Logic.upd (I32 s.cst) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with cst := Sparse.RefineSg.upd s.cst c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bcst, C.ocst, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.as.unch hu (by bne), actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), upd_I32' s.cst c x ▸ harr, h.aq.unch hu (by bne), h.hits.unch hu (by bne), h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), h.vm2.unch hu (by bne), h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

theorem MemOk.setAq {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bact (elemOfs .Mint32 (base C.oact) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bact (base C.oact) (Logic.upd (I32 s.act) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with act := Sparse.RefineSg.upd s.act c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bact, C.oact, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.as.unch hu (by bne), actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), h.cst.unch hu (by bne), upd_I32' s.act c x ▸ harr, h.hits.unch hu (by bne), h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), h.vm2.unch hu (by bne), h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

theorem MemOk.setHits {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bhits (elemOfs .Mint32 (base C.ohits) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bhits (base C.ohits) (Logic.upd (I32 s.hits) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with hits := Sparse.RefineSg.upd s.hits c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bhits, C.ohits, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.as.unch hu (by bne), actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), upd_I32' s.hits c x ▸ harr, h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), h.vm2.unch hu (by bne), h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

theorem MemOk.setHcl {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bhcl (elemOfs .Mint32 (base C.ohcl) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bhcl (base C.ohcl) (Logic.upd (I32 s.hcl) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with hcl := Sparse.RefineSg.upd s.hcl c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bhcl, C.ohcl, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.as.unch hu (by bne), actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), h.hits.unch hu (by bne), upd_I32' s.hcl c x ▸ harr, h.vm1.unch hu (by bne), h.vm2.unch hu (by bne), h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

theorem MemOk.setVm1 {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.vm1sz) {x : Int}
    (hst : Mem.store .Mint16signed m C.bvm1 (elemOfs .Mint16signed (base C.ovm1) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint16signed C.bvm1 (base C.ovm1) (Logic.upd (I32 s.vm1) c (.Vint (ir x))) C.P.vm1sz) :
    MemOk C m' { s with vm1 := Sparse.RefineSg.upd s.vm1 c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bvm1, C.ovm1, 2 * C.P.vm1sz, true, false⟩) (by simp [Ctx.locs]) rfl h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.as.unch hu (by bne), actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), h.hits.unch hu (by bne), h.hcl.unch hu (by bne), upd_I32' s.vm1 c x ▸ harr, h.vm2.unch hu (by bne), h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

theorem MemOk.setVm2 {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.vm2sz) {x : Int}
    (hst : Mem.store .Mint16signed m C.bvm2 (elemOfs .Mint16signed (base C.ovm2) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint16signed C.bvm2 (base C.ovm2) (Logic.upd (I32 s.vm2) c (.Vint (ir x))) C.P.vm2sz) :
    MemOk C m' { s with vm2 := Sparse.RefineSg.upd s.vm2 c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bvm2, C.ovm2, 2 * C.P.vm2sz, true, false⟩) (by simp [Ctx.locs]) rfl h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.as.unch hu (by bne), actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), h.hits.unch hu (by bne), h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), upd_I32' s.vm2 c x ▸ harr, h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

theorem MemOk.setAs {m m' : mem} {s : St} (h : MemOk C m s) {k : Nat} (hk : k < C.P.m) {x : BitVec 64}
    (hst : Mem.store .Mint64 m C.bas (elemOfs .Mint64 (base C.oas) k) (.Vlong (w2l x)) = some m')
    (harr : ArrayAt m' .Mint64 C.bas (base C.oas) (W64 (Sparse.RefineSg.upd s.active k x)) C.P.m) :
    MemOk C m' { s with active := Sparse.RefineSg.upd s.active k x } := by
  have hu := unch_of hst
  have hB : ∀ j < C.P.m, Mem.loadbytes m' C.bas (elemOfs .Mint64 (base C.oas) j) (zOfInt 8) =
      some (toMem (RefineCells.leBytes 8 ((Sparse.RefineSg.upd s.active k x) j).toNat)) := by
    intro j hj
    by_cases e : j = k
    · subst e
      have := Mem.loadbytes_store_same _ _ _ _ _ _ hst
      rw [encode_long, bv64_w2l] at this
      rw [show zOfInt 8 = size_chunk .Mint64 from rfl]
      simpa [Sparse.RefineSg.upd] using this
    · rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ ?_, h.asB j hj]
      · simp [Sparse.RefineSg.upd, e]
      · right; right
        rcases Nat.lt_or_gt_of_ne e with e | e
        · left
          simp only [Z_le_iff, intOfZ_add, elemOfs, intOfZ_zOfInt]
          show _ + 8 ≤ _
          have : (j : Int) + 1 ≤ k := by omega
          simp only [csize]
          show _ + 8 * (j : Int) + 8 ≤ _ + 8 * (k : Int)
          omega
        · right
          simp only [Z_le_iff, intOfZ_add, elemOfs, intOfZ_zOfInt]
          simp only [csize]
          show _ + 8 * (k : Int) + 8 ≤ _ + 8 * (j : Int)
          omega
  exact ⟨agrees_store (l := ⟨C.bas, C.oas, 8 * C.P.m, true, true⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl hk,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), harr, hB, h.v.store hst (by bne), h.d.unch hu (by bne), h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), h.hits.unch hu (by bne), h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), h.vm2.unch hu (by bne), h.stk.unch hu (by bne), tail_store h.tail hst,
    bm_store h.bm hst (.inl (by bne))⟩

/-- `MemOk` does not see the scalars. -/
theorem MemOk.scal {m : mem} {s : St} (h : MemOk C m s) (a b : Nat) (c d e : Int) :
    MemOk C m { s with nactive := a, longcode := b, numcells := c, mv1 := d, mv2 := e } :=
  ⟨h.agrees, h.lab, h.ptn, h.as, h.asB, h.v, h.d, h.e, h.cst, h.aq, h.hits, h.hcl, h.vm1, h.vm2,
    h.stk, h.tail, h.bm⟩

end

end NautyVerified.Proofs.RefineSg
