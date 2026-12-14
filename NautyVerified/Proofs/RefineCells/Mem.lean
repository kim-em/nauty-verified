import NautyVerified.Proofs.RefineCells.Base

/-!
# `refine_cells`'s memory, against the model's state

`Ctx` fixes the struct's block, the nine regions' blocks and offsets (and `posp`'s, in
`bucket`'s block after `bucket`'s `n + 2` entries), the read-only
inputs `P` and the entry memory `m0`. `MemOk C m s` says memory `m` holds the
model state `s`: each `int` region as an `ArrayAt` of `s`'s values, `active` as an
`ArrayAt` of words together with its bytes, the graph and `workset` as loads, and
`m` agrees with `m0` outside the written regions (`Footprint.Agrees`). The `set*`
lemmas turn a store into one region into the model's update.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Hybrid.Footprint
open NautyVerified.RefineCells (Par St)

/-- An `int` array's values. -/
abbrev I32 (f : Nat → Int) : Nat → val := fun i => .Vint (ir (f i))

/-- A word array's values. -/
abbrev W64 (f : Nat → BitVec 64) : Nat → val := fun k => .Vlong (w2l (f k))

/-- A read-only word array: its loads. -/
structure RO (m : mem) (b : block) (base : Int) (w : Nat → BitVec 64) (K : Nat) : Prop where
  base_nonneg : 0 ≤ base
  fits : base + 8 * K < 2 ^ 64
  load : ∀ k < K, Mem.load .Mint64 m b (elemOfs .Mint64 base k) = some (.Vlong (w2l (w k)))

theorem ptrofs_eq_of_base {x y : ptrofs} (h : base x = base y) : x = y := by
  apply bvp_inj.1
  apply BitVec.eq_of_toNat_eq
  simp only [base, intOfZ_Ptrofs_unsigned] at h
  omega

/-- An offset `k` from `o` that does not wrap. -/
theorem base_add_nat {o : ptrofs} {k : Nat} (h : base o + k < 2 ^ 64) :
    base (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat k))) = base o + k := by
  simp only [base, intOfZ_Ptrofs_unsigned, bvp_add, bvp_repr, zofNat, intOfZ_zOfInt,
    BitVec.toNat_add, BitVec.toNat_ofInt] at h ⊢
  have hk : (k : Int) < 2 ^ 64 := by omega
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  rw [Nat.mod_eq_of_lt (by omega)]
  push_cast; rfl

structure Ctx where
  bs : block
  bg : block
  blab : block
  bptn : block
  bnc : block
  bcnt : block
  bact : block
  bws : block
  bbk : block
  bwp : block
  og : ptrofs
  olab : ptrofs
  optn : ptrofs
  onc : ptrofs
  ocnt : ptrofs
  oact : ptrofs
  ows : ptrofs
  obk : ptrofs
  owp : ptrofs
  /-- `posp = bucket + (n + 2)`, in `bucket`'s block. -/
  opp : ptrofs
  P : Par
  m0 : mem
  opp_eq : base opp = base obk + 4 * (P.n + 2)
  distinct : [bs, bg, blab, bptn, bnc, bcnt, bact, bws, bbk, bwp].Pairwise (· ≠ ·)
  /-- The struct's offset in its block: the struct's 112 bytes do not wrap. -/
  os : ptrofs
  os_fit : base os + 112 < 2 ^ 64

/-- The struct's `hint`/`maxpos` pair. -/
abbrev Ctx.ohm (C : Ctx) : ptrofs := Ptrofs.add C.os (Ptrofs.repr (ZArith.BinInt.Z.of_nat 92))

/-- The regions' locations. -/
def Ctx.locs (C : Ctx) : List Loc :=
  [⟨C.bg, C.og, 8 * C.P.m * C.P.n, false, true⟩, ⟨C.blab, C.olab, 4 * C.P.n, true, false⟩,
   ⟨C.bptn, C.optn, 4 * C.P.n, true, false⟩, ⟨C.bnc, C.onc, 4, true, false⟩,
   ⟨C.bcnt, C.ocnt, 4 * C.P.n, true, false⟩, ⟨C.bact, C.oact, 8 * C.P.m, true, true⟩,
   ⟨C.bws, C.ows, 8 * C.P.m, false, true⟩, ⟨C.bbk, C.obk, 4 * (C.P.n + 2), true, false⟩,
   ⟨C.bwp, C.owp, 4 * C.P.n, true, false⟩, ⟨C.bs, C.ohm, 8, true, false⟩,
   ⟨C.bbk, C.opp, 4 * C.P.n, true, false⟩]

/-- Memory `m` holds the model state `s`. -/
structure MemOk (C : Ctx) (m : mem) (s : St) : Prop where
  agrees : Agrees C.m0 C.locs m
  lab : ArrayAt m .Mint32 C.blab (base C.olab) (I32 s.lab) C.P.n
  ptn : ArrayAt m .Mint32 C.bptn (base C.optn) (I32 s.ptn) C.P.n
  nc : ArrayAt m .Mint32 C.bnc (base C.onc) (I32 fun _ => s.numcells) 1
  count : ArrayAt m .Mint32 C.bcnt (base C.ocnt) (I32 s.count) C.P.n
  act : ArrayAt m .Mint64 C.bact (base C.oact) (W64 s.active) C.P.m
  actB : ∀ k < C.P.m, Mem.loadbytes m C.bact (elemOfs .Mint64 (base C.oact) k) (zOfInt 8) =
    some (toMem (RefineCells.leBytes 8 (s.active k).toNat))
  bucket : ArrayAt m .Mint32 C.bbk (base C.obk) (I32 s.bucket) (C.P.n + 2)
  wp : ArrayAt m .Mint32 C.bwp (base C.owp) (I32 s.workperm) C.P.n
  g : RO m C.bg (base C.og) C.P.g (C.P.m * C.P.n)
  ws : RO m C.bws (base C.ows) C.P.ws C.P.m
  posp : ArrayAt m .Mint32 C.bbk (base C.opp) (I32 s.posp) C.P.n

theorem upd_I32 (f : Nat → Int) (c : Nat) (x : Int) :
    Logic.upd (I32 f) c (.Vint (ir x)) = I32 (RefineCells.upd f c x) := by
  funext j
  simp only [Logic.upd, RefineCells.upd, I32]
  split <;> rfl

theorem upd_W64 (f : Nat → BitVec 64) (c : Nat) (x : BitVec 64) :
    (fun k => val.Vlong (w2l (RefineCells.upd f c x k))) = W64 (RefineCells.upd f c x) := rfl

theorem RO.store {m m' : mem} {b : block} {base : Int} {w : Nat → BitVec 64} {K : Nat}
    (h : RO m b base w K) {chunk : memory_chunk} {b' : block} {o : Z} {v : val}
    (hst : Mem.store chunk m b' o v = some m') (hb : b ≠ b') : RO m' b base w K :=
  ⟨h.base_nonneg, h.fits, fun k hk => by
    rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inl hb)]; exact h.load k hk⟩

theorem actB_store {m m' : mem} {b : block} {base : Int} {f : Nat → BitVec 64} {M : Nat}
    (h : ∀ k < M, Mem.loadbytes m b (elemOfs .Mint64 base k) (zOfInt 8) =
      some (toMem (RefineCells.leBytes 8 (f k).toNat)))
    {chunk : memory_chunk} {b' : block} {o : Z} {v : val}
    (hst : Mem.store chunk m b' o v = some m') (hb : b ≠ b') :
    ∀ k < M, Mem.loadbytes m' b (elemOfs .Mint64 base k) (zOfInt 8) =
      some (toMem (RefineCells.leBytes 8 (f k).toNat)) := fun k hk => by
  rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ (.inl hb)]; exact h k hk

/-- The `j`th written region contains each store into it. -/
theorem inW {ls : List Loc} {l : Loc} (hl : l ∈ ls) (hw : l.writes = true) {o : Int} {sz : Nat}
    (hlo : intOfZ (Ptrofs.unsigned l.ofs) ≤ o) (hhi : o + sz ≤ intOfZ (Ptrofs.unsigned l.ofs) + l.len) :
    ∀ z : Z, intOfZ (zOfInt o) ≤ intOfZ z → intOfZ z < intOfZ (zOfInt o) + sz → InWritten ls l.b z := by
  intro z h1 h2
  rw [intOfZ_zOfInt] at h1 h2
  exact ⟨l, hl, hw, rfl, by omega, by omega⟩

section
variable {C : Ctx}

theorem Ctx.ne (C : Ctx) {i j : Nat} (hij : i < j) (hj : j < 10) :
    [C.bs, C.bg, C.blab, C.bptn, C.bnc, C.bcnt, C.bact, C.bws, C.bbk, C.bwp][i]'(by simp; omega) ≠
      [C.bs, C.bg, C.blab, C.bptn, C.bnc, C.bcnt, C.bact, C.bws, C.bbk, C.bwp][j]'(by simp; omega) :=
  List.pairwise_iff_getElem.mp C.distinct i j _ _ hij

/-- Store-into-region boilerplate: everything but block `b` is unchanged. -/
theorem unch_of {m m' : mem} {chunk : memory_chunk} {b : block} {o : Z} {v : val}
    (hst : Mem.store chunk m b o v = some m') : Unch m m' (· = b) := Unch.store hst rfl

set_option hygiene false in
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
  | exact C.ne (i := 5) (j := 6) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 6) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 5) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 5) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 7) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 7) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 6) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 6) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 7) (j := 8) (by decide) (by decide)
  | exact (C.ne (i := 7) (j := 8) (by decide) (by decide)).symm
  | exact C.ne (i := 7) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 7) (j := 9) (by decide) (by decide)).symm
  | exact C.ne (i := 8) (j := 9) (by decide) (by decide)
  | exact (C.ne (i := 8) (j := 9) (by decide) (by decide)).symm)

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

theorem MemOk.setLab {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.blab (elemOfs .Mint32 (base C.olab) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.blab (base C.olab) (Logic.upd (I32 s.lab) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with lab := RefineCells.upd s.lab c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.blab, C.olab, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl hc, upd_I32 s.lab c x ▸ harr,
    h.ptn.unch hu (by bne), h.nc.unch hu (by bne), h.count.unch hu (by bne), h.act.unch hu (by bne),
    actB_store h.actB hst (by bne), h.bucket.unch hu (by bne), h.wp.unch hu (by bne),
    h.g.store hst (by bne), h.ws.store hst (by bne), h.posp.unch hu (by bne)⟩

theorem MemOk.setPtn {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bptn (elemOfs .Mint32 (base C.optn) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bptn (base C.optn) (Logic.upd (I32 s.ptn) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with ptn := RefineCells.upd s.ptn c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bptn, C.optn, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), upd_I32 s.ptn c x ▸ harr, h.nc.unch hu (by bne), h.count.unch hu (by bne), h.act.unch hu (by bne), actB_store h.actB hst (by bne), h.bucket.unch hu (by bne), h.wp.unch hu (by bne), h.g.store hst (by bne), h.ws.store hst (by bne), h.posp.unch hu (by bne)⟩

theorem MemOk.setCount {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bcnt (elemOfs .Mint32 (base C.ocnt) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bcnt (base C.ocnt) (Logic.upd (I32 s.count) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with count := RefineCells.upd s.count c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bcnt, C.ocnt, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.nc.unch hu (by bne), upd_I32 s.count c x ▸ harr, h.act.unch hu (by bne), actB_store h.actB hst (by bne), h.bucket.unch hu (by bne), h.wp.unch hu (by bne), h.g.store hst (by bne), h.ws.store hst (by bne), h.posp.unch hu (by bne)⟩

/-- A store into `bucket` misses `posp`. -/
theorem bucket_posp_far {c : Nat} (hc : c < C.P.n + 2) :
    C.bbk ≠ C.bbk ∨ intOfZ (elemOfs .Mint32 (base C.obk) c) + csize .Mint32 ≤ base C.opp ∨
      base C.opp + csize .Mint32 * C.P.n ≤ intOfZ (elemOfs .Mint32 (base C.obk) c) := by
  right; left
  have h4 : csize .Mint32 = 4 := rfl
  have := C.opp_eq
  have := base_nonneg C.obk
  simp only [elemOfs, intOfZ_zOfInt, h4]
  omega

/-- A store into `posp` misses `bucket`. -/
theorem posp_bucket_far (c : Nat) :
    C.bbk ≠ C.bbk ∨ intOfZ (elemOfs .Mint32 (base C.opp) c) + csize .Mint32 ≤ base C.obk ∨
      base C.obk + csize .Mint32 * (C.P.n + 2 : Nat) ≤ intOfZ (elemOfs .Mint32 (base C.opp) c) := by
  right; right
  have h4 : csize .Mint32 = 4 := rfl
  have := C.opp_eq
  simp only [elemOfs, intOfZ_zOfInt, h4]
  push_cast
  omega

theorem MemOk.setPosp {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bbk (elemOfs .Mint32 (base C.opp) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bbk (base C.opp) (Logic.upd (I32 s.posp) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with posp := RefineCells.upd s.posp c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bbk, C.opp, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.nc.unch hu (by bne), h.count.unch hu (by bne),
    h.act.unch hu (by bne), actB_store h.actB hst (by bne), h.bucket.store_away hst (posp_bucket_far c),
    h.wp.unch hu (by bne), h.g.store hst (by bne), h.ws.store hst (by bne), upd_I32 s.posp c x ▸ harr⟩

theorem MemOk.setBucket {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < (C.P.n + 2)) {x : Int}
    (hst : Mem.store .Mint32 m C.bbk (elemOfs .Mint32 (base C.obk) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bbk (base C.obk) (Logic.upd (I32 s.bucket) c (.Vint (ir x))) (C.P.n + 2)) :
    MemOk C m' { s with bucket := RefineCells.upd s.bucket c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bbk, C.obk, 4 * (C.P.n + 2), true, false⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.nc.unch hu (by bne), h.count.unch hu (by bne), h.act.unch hu (by bne), actB_store h.actB hst (by bne), upd_I32 s.bucket c x ▸ harr, h.wp.unch hu (by bne), h.g.store hst (by bne), h.ws.store hst (by bne), h.posp.store_away hst (bucket_posp_far hc)⟩

theorem MemOk.setWp {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < C.P.n) {x : Int}
    (hst : Mem.store .Mint32 m C.bwp (elemOfs .Mint32 (base C.owp) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bwp (base C.owp) (Logic.upd (I32 s.workperm) c (.Vint (ir x))) C.P.n) :
    MemOk C m' { s with workperm := RefineCells.upd s.workperm c x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bwp, C.owp, 4 * C.P.n, true, false⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl hc,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.nc.unch hu (by bne), h.count.unch hu (by bne), h.act.unch hu (by bne), actB_store h.actB hst (by bne), h.bucket.unch hu (by bne), upd_I32 s.workperm c x ▸ harr, h.g.store hst (by bne), h.ws.store hst (by bne), h.posp.unch hu (by bne)⟩

theorem MemOk.setNc {m m' : mem} {s : St} (h : MemOk C m s) {x : Int}
    (hst : Mem.store .Mint32 m C.bnc (elemOfs .Mint32 (base C.onc) 0) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bnc (base C.onc) (Logic.upd (I32 fun _ => s.numcells) 0 (.Vint (ir x))) 1) :
    MemOk C m' { s with numcells := x } := by
  have hu := unch_of hst
  exact ⟨agrees_store (l := ⟨C.bnc, C.onc, 4, true, false⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl (Nat.zero_lt_one),
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), harr.congr (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp [Logic.upd, I32]), h.count.unch hu (by bne), h.act.unch hu (by bne), actB_store h.actB hst (by bne), h.bucket.unch hu (by bne), h.wp.unch hu (by bne), h.g.store hst (by bne), h.ws.store hst (by bne), h.posp.unch hu (by bne)⟩

theorem MemOk.setAct {m m' : mem} {s : St} (h : MemOk C m s) {k : Nat} (hk : k < C.P.m) {x : BitVec 64}
    (hst : Mem.store .Mint64 m C.bact (elemOfs .Mint64 (base C.oact) k) (.Vlong (w2l x)) = some m')
    (harr : ArrayAt m' .Mint64 C.bact (base C.oact) (W64 (RefineCells.upd s.active k x)) C.P.m) :
    MemOk C m' { s with active := RefineCells.upd s.active k x } := by
  have hu := unch_of hst
  have hB : ∀ j < C.P.m, Mem.loadbytes m' C.bact (elemOfs .Mint64 (base C.oact) j) (zOfInt 8) =
      some (toMem (RefineCells.leBytes 8 ((RefineCells.upd s.active k x) j).toNat)) := by
    intro j hj
    by_cases e : j = k
    · subst e
      have := Mem.loadbytes_store_same _ _ _ _ _ _ hst
      rw [encode_long, bv64_w2l] at this
      rw [show zOfInt 8 = size_chunk .Mint64 from rfl]
      simpa [RefineCells.upd] using this
    · rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ ?_, h.actB j hj]
      · simp [RefineCells.upd, e]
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
  exact ⟨agrees_store (l := ⟨C.bact, C.oact, 8 * C.P.m, true, true⟩) (by simp [Ctx.locs]) rfl
      h.agrees hst rfl rfl hk,
    h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.nc.unch hu (by bne), h.count.unch hu (by bne), harr, hB, h.bucket.unch hu (by bne), h.wp.unch hu (by bne), h.g.store hst (by bne), h.ws.store hst (by bne), h.posp.unch hu (by bne)⟩

end

end NautyVerified.Proofs.RefineCells
