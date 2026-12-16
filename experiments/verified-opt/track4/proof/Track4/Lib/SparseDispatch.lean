import Track4.Sparse.Program
import HexGraphIso.Nauty.Sparse.Search
import NautyVerified.Spec.SparseNodeOk
import NautyVerified.Spec.SparseRefine
import Track4.Shared.Lib.NautyStateSpec
import Track4.Shared.Lib.Refine
import Track4.Shared.Lib.RomInv
import Track4.Shared.Lib.Target

/-!
# The sparse dispatch contracts (statements only)

Design statements for the sparse ELF (`Track4.Sparse.sparseImage`); see
`lead/SPARSE-DESIGN.md`. Nothing here is proved: this file fixes the memory predicates and the
contracts the `dispatch_sparse` procedures must meet, so that the leaf agents and the search
port code against the same Lean statements.

* nausparse.c's statics: `NausparseF`/`nausparseR` (`0x4343b0`, `0x70` bytes), the two mark
  stamps in `.data` (`vmark2_val` `0x414080`, `vmark1_val` `0x414082`, both 32000 initially),
  `MarksAt` (stamp in `[1, 32000]`, every mark in `[0, stamp]`), `HitsAt` (`work3` = `HITS`,
  `int`-range naturals), `NausparseAt snSz sn` (replaces `NaugraphAt dnSz dn`).
* the input graph: `SgAt sg L G` (replaces `GraphAt g M gw rows`), a `sparsegraph` struct at
  `sg` with its `v`, `d`, `e` arrays at `L`, holding `G : Hex.SparseGraph n`.
* the canonical store: `CanonSgAt c L R sr` (replaces `CanongAt c M rows sr`).
* the contracts `IsautomSgC`, `TestcanlabSgC`, `UpdatecanSgC`, `RefineSgC`, `CheapautomSgC`,
  `TargetcellSgC`, `InitSgC`, `NausparseFreedynC`, `NausparseCheckC`, and the bundle
  `SparseDispatchBundle`.

Every model function is HexGraphIso's sparse one at the graph view `Sparse.Graph.ofGraph G`
(`Sparse.isautom`, `Sparse.testcanlab`, `Sparse.updatecan`, `Sparse.refine` (fresh scratch),
`Sparse.targetcell`, `cheapautom`). The search state's ghost `Scratch` never appears in memory;
`NautyVerified.Spec.refineWith_refine` and HexGraphIso's `maketargetCached_eq` relate the
policy's cached `visit`/`chooseTarget` to these.
-/

namespace Track4.SparseDispatch

open Std Std.ExtHashMap
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Kraken.Stack (Owned)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sparse Track4.NautyState Track4.RefineC

/-! ## Addresses in the sparse image -/

/-- The `isautom` slot's value: track 3's `t3s_isautom` (sparse iteration 9). -/
abbrev isautomSgA : Int := 0x40edc0
/-- gcc's `isautom_sg` (dead code but for `t3s_isautom`'s guard, which falls back to it). -/
abbrev oldIsautomSgA : Int := 0x409a80
abbrev testcanlabSgA : Int := 0x409ca0
abbrev updatecanSgA : Int := 0x409200
abbrev refineSgA : Int := 0x40aa40
/-- The `cheapautom` slot's value: track 3's `t3s_cheapautom2` (sparse iteration 9). -/
abbrev cheapautomSgA : Int := 0x40ef80
/-- track 3's `t3s_cheapautom` of sparse iteration 4 (dead code since iteration 9). -/
abbrev oldT3CheapautomSgA : Int := 0x40dd00
/-- gcc's `cheapautom_sg` (dead code but for `t3s_cheapautom`'s guard, which falls back to it). -/
abbrev oldCheapautomSgA : Int := 0x409530
/-- The `targetcell` slot's value: track 3's `t3s_targetcell` (sparse iteration 1). -/
abbrev targetcellSgA : Int := 0x40d730
/-- gcc's `targetcell_sg` (dead code but for `t3s_targetcell`'s guard, which falls back to it). -/
abbrev oldTargetcellSgA : Int := 0x409610
abbrev nausparseFreedynA : Int := 0x4090e0
abbrev nausparseCheckA : Int := 0x4095b0
abbrev initSgA : Int := 0x409420
/-- `emit_generator` (sparse_main.c's `userautomproc`). -/
abbrev emitGeneratorSA : Int := 0x402030
/-- `maketargetcell`, `doref`, the nodes and `nauty()` (dense `+ 0x50`). -/
abbrev maketargetcellSA : Int := 0x406070
abbrev dorefSA : Int := 0x407440
abbrev othernode0SA : Int := 0x402250
abbrev firstpathnode0SA : Int := 0x403000
abbrev nautySA : Int := 0x403df0
abbrev sparsenautyA : Int := 0x40d580

/-- nausparse.c's `bit[]` (read by `refine_sg`'s `ADDELEMENT`/`DELELEMENT`). -/
abbrev sparseBit : BitVec 64 := 0x411aa0#64
/-- nauty.c's and nautil.c's `bit[]` in the sparse image (dense `0x40d740`, `0x40d9a0`). -/
abbrev nautyBitS : BitVec 64 := 0x411620#64
abbrev nautilBitS : BitVec 64 := 0x411880#64
/-- nausparse.c's `.bss` pairs and the two `.data` stamps. -/
abbrev nausparseBase : BitVec 64 := 0x4343b0#64
abbrev vmark2ValA : BitVec 64 := 0x414080#64
abbrev vmark1ValA : BitVec 64 := 0x414082#64
/-- freestanding.c's allocator pointers in the sparse image (dense `0x410120`, `0x410118`). -/
abbrev arenaS : BitVec 64 := 0x414140#64
abbrev arenaEndS : BitVec 64 := 0x414138#64

/-! ## Stack budgets (bytes below the return address; from the prologues in `sparse.dis`)

Frame = pushes + `sub`; a callee adds 8 (its return address) and its own budget.
`nauty_zalloc` = `calloc` (24), `memset`/`free`/`nextelement` 0. `sortints`/`sortindirect`
(48 + 0x220) use 0x78 bytes of red zone below their `sub`, so they reserve 128 more. -/

abbrev sortD : Nat := 48 + 0x220 + 128          -- 720
abbrev distvalsD : Nat := 48 + 0x18 + 8 + 24     -- 104
abbrev isautomSgD : Nat := 48 + 0x48 + 8 + 24    -- 152
abbrev testcanlabSgD : Nat := 48 + 0x68 + 8 + 24 -- 184
abbrev updatecanSgD : Nat := 48 + 0x48 + 8 + 24  -- 152
abbrev refineSgD : Nat := 48 + 0x88 + 8 + sortD  -- 912
abbrev targetcellSgD : Nat := 48 + 0x48 + 8 + 24 -- 152
abbrev cheapautomSgD : Nat := 0
abbrev initSgD : Nat := 16 + 8 + 8 + 24          -- 56
abbrev nausparseFreedynD : Nat := 8 + 8          -- 16
abbrev nausparseCheckD : Nat := 8

/-! ## The allocator at the sparse addresses -/

/-- `HeapAt` with the sparse image's `arena`/`arena_end`. -/
def HeapAtS (a e : Nat) : Mem 64 → Prop :=
  cell 8 arenaS (a : Int) ⋆ cell 8 arenaEndS (e : Int) ⋆ Owned (e - a) (BitVec.ofNat 64 a) ⋆ Junk

/-- `Heap` for the sparse image. -/
def HeapS : Mem 64 → Prop := fun m =>
  ∃ a e : Nat, a ≤ e ∧ e ≤ 2 ^ 47 ∧ a % 16 = 0 ∧ (a = 0 → e = 0) ∧ HeapAtS a e m

/-! ## nausparse.c's statics -/

/-- nausparse.c's `DYNALLSTAT` pairs from `0x4343b0`, in address order. -/
inductive NausparseF where
  | snworkSz | snwork | work4Sz | work4 | work3Sz | work3 | work2Sz | work2
  | work1Sz | work1 | vmark2Sz | vmark2 | vmark1Sz | vmark1
  deriving DecidableEq, Repr

namespace NausparseF

def off : NausparseF → Nat
  | .snworkSz => 0x00 | .snwork => 0x08 | .work4Sz => 0x10 | .work4 => 0x18
  | .work3Sz => 0x20 | .work3 => 0x28 | .work2Sz => 0x30 | .work2 => 0x38
  | .work1Sz => 0x40 | .work1 => 0x48 | .vmark2Sz => 0x50 | .vmark2 => 0x58
  | .vmark1Sz => 0x60 | .vmark1 => 0x68

def width : NausparseF → Nat := fun _ => 8

def all : List NausparseF :=
  [.snworkSz, .snwork, .work4Sz, .work4, .work3Sz, .work3, .work2Sz, .work2, .work1Sz, .work1,
    .vmark2Sz, .vmark2, .vmark1Sz, .vmark1]

theorem mem_all (f : NausparseF) : f ∈ all := by cases f <;> decide
theorem nodup_all : all.Nodup := by decide

end NausparseF

/-- nausparse.c's `.bss` statics (`0x70` bytes, directly after nautil.c's). -/
def nausparseR : Region NausparseF where
  all := NausparseF.all
  width := NausparseF.width
  addr f := nausparseBase + BitVec.ofNat 64 f.off
  nodup := NausparseF.nodup_all
  complete := NausparseF.mem_all

/-- `work4`'s `DYNALLSTAT` block: a `DynBlock` whose pointer, when the block is nonempty, is at
least 16 (`nauty_zalloc` returns nonzero 16-aligned pointers). `refine_sg` passes `work4` to
`sortints` (`HITCELL`), whose contract needs `4 ≤ p`. -/
def DynBlock16 (k : Nat) (cap p : Int) : Mem 64 → Prop := fun m =>
  (cap.toNat = 0 ∨ 16 ≤ p) ∧ DynBlock k cap p m

theorem DynBlock16.dyn {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock16 k cap p m) :
    DynBlock k cap p m := h.2

theorem DynBlock16.intro {k : Nat} {cap p : Int} {m : Mem 64} (h16 : cap.toNat = 0 ∨ 16 ≤ p)
    (h : DynBlock k cap p m) : DynBlock16 k cap p m := ⟨h16, h⟩

theorem DynBlock16.bound {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock16 k cap p m)
    (hc : cap.toNat ≠ 0) : 0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47 := h.2.bound hc

theorem DynBlock16.bound16 {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock16 k cap p m)
    (hc : cap.toNat ≠ 0) : 16 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47 :=
  ⟨h.1.resolve_left hc, (h.2.bound hc).2⟩

theorem DynBlock16.cap_nonneg {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock16 k cap p m) :
    0 ≤ cap := h.2.cap_nonneg

theorem DynBlock16.owned {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock16 k cap p m) :
    Owned (k * cap.toNat) (BitVec.ofInt 64 p) m := h.2.owned

theorem DynBlock16.zero (k : Nat) (p : Int) : DynBlock16 k 0 p = emp := by
  funext m
  simp only [DynBlock16, Int.toNat_zero, true_or, true_and, Track4.NautyState.DynBlock.zero]

/-- A `vmark` array: the stamp at `valA` (a `short` in `[1, 32000]`) and `cap` `short` marks at
`p`, each in `[0, stamp]`. The marks persist between calls; this bound is what makes the next
`RESETMARKS` correct (a stale mark never equals the new stamp). -/
def MarksAt (valA : BitVec 64) (cap p : Int) : Mem 64 → Prop := fun m =>
  ∃ (val : Int) (mk : Nat → Int), 1 ≤ val ∧ val ≤ 32000 ∧
    (∀ i < cap.toNat, 0 ≤ mk i ∧ mk i ≤ val) ∧ 0 ≤ cap ∧
    (cap.toNat = 0 ∨ (0 ≤ p ∧ p + 2 * cap.toNat ≤ 2 ^ 47)) ∧
    (cell 2 valA val ⋆ CellsAt 2 (BitVec.ofInt 64 p) mk cap.toNat) m

/-- `work3` (`HITS`): `cap` `int`s at `p`, each a natural below `2^31` (Clight `HitsOk`). -/
def HitsAt (cap p : Int) : Mem 64 → Prop := fun m =>
  ∃ T : Nat → Int, (∀ i < cap.toNat, 0 ≤ T i ∧ T i < 2 ^ 31) ∧ 0 ≤ cap ∧
    (cap.toNat = 0 ∨ (0 ≤ p ∧ p + 4 * cap.toNat ≤ 2 ^ 47)) ∧
    CellsAt 4 (BitVec.ofInt 64 p) T cap.toNat m

/-- **nausparse.c's statics** with `snwork`'s pair `(snSz, sn)` (the automorphism workspace,
owned elsewhere as `AutosAt`), the four work arrays wherever their last allocation put them
(contents irrelevant except `HITS`; `work4` nonempty at `≥ 16`, `DynBlock16`), and the two mark arrays with their stamps. Replaces
`NaugraphAt dnSz dn`. -/
def NausparseAt (snSz sn : Int) : Mem 64 → Prop := fun m =>
  ∃ b : NausparseF → Int, b .snworkSz = snSz ∧ b .snwork = sn ∧
    (nausparseR.At b ⋆ MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
      DynBlock 4 (b .work2Sz) (b .work2) ⋆ HitsAt (b .work3Sz) (b .work3) ⋆
      DynBlock16 4 (b .work4Sz) (b .work4)) m

/-! ## `sparsegraph`s

`struct sparsegraph` (80 bytes): `nde` (size_t, 0), `v` (size_t *, 8), `nv` (int, 16), pad (20),
`d` (int *, 24), `e` (int *, 32), `w` (sg_weight *, 40), `vlen`, `dlen`, `elen`, `wlen`
(size_t, 48..80). -/

/-- The arrays of a `sparsegraph`. -/
structure SgLoc where
  v : BitVec 64
  d : BitVec 64
  e : BitVec 64

/-- No-wrap and size facts of a `sparsegraph` at `sg` with arrays `L` on `n` vertices and `nde`
edge entries (all from the allocator in `sparse_main`/`init_sg`). -/
structure SgBounds (sg : BitVec 64) (L : SgLoc) (n nde : Nat) : Prop where
  n0 : 0 < n
  nlt : n < 2 ^ 30
  ndeLt : 4 * nde ≤ 2 ^ 40
  sgLt : sg.toNat + 80 ≤ 2 ^ 47
  vLt : L.v.toNat + 8 * n ≤ 2 ^ 47
  dLt : L.d.toNat + 4 * n ≤ 2 ^ 47
  eLt : L.e.toNat + 4 * nde ≤ 2 ^ 47

/-- **The input graph** `G` at `sg` (replaces `GraphAt g M gw rows`): the struct with `nde`,
`v`, `nv = n`, `d`, `e`, `w = NULL` (lengths unconstrained), `v[i] = G.offsets[i]`,
`d[i] = degree i`, `e[j] = neighbor j`. -/
def SgAt {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  fun m =>
  let g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G
  SgBounds sg L n G.neighbors.size ∧
    (cell 8 sg (G.neighbors.size : Int) ⋆ cell 8 (sg + 8) (ptr L.v) ⋆ cell 4 (sg + 16) n ⋆
      Owned 4 (sg + 20) ⋆ cell 8 (sg + 24) (ptr L.d) ⋆ cell 8 (sg + 32) (ptr L.e) ⋆
      cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48) ⋆
      CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      CellsAt 4 L.d (fun i => (g.degree i : Int)) n ⋆
      CellsAt 4 L.e (fun j => (g.neighbor j : Int)) G.neighbors.size) m

/-- The first `sr` rows of the store `R` in the value functions (Clight `CanonRows`). -/
def baseRows {n : Nat} (R : Hex.GraphIso.Nauty.Sparse.Rows n) (sr : Nat) : Nat :=
  if sr = 0 then 0 else R.offsets[sr]!

structure CanonRowsI {n : Nat} (R : Hex.GraphIso.Nauty.Sparse.Rows n) (sr : Nat)
    (vv dv ev : Nat → Int) : Prop where
  bound : sr ≤ n
  mono : ∀ i < sr, R.offsets[i]! ≤ R.offsets[i + 1]!
  v : ∀ i < sr, vv i = R.offsets[i]!
  d : ∀ i < sr, dv i = R.degree i
  e : ∀ j < baseRows R sr, ev j = R.neighbors[j]!
  base_le : baseRows R sr ≤ R.neighbors.size
  deg : ∀ i < sr, R.degree i ≤ n
  small : ∀ j < baseRows R sr, R.neighbors[j]! < n

/-- **The canonical store** `R` at `c` with arrays `L` (allocated by `init_sg`: `n`, `n` and
`R.neighbors.size = nde` entries), its first `sr` rows meaningful (replaces
`CanongAt c M rows sr`). `nde`, `nv` and the lengths are whatever `init_sg`/`updatecan_sg`
last wrote; `w` is `NULL` (`SG_INIT`). -/
def CanonSgAt {n : Nat} (c : BitVec 64) (L : SgLoc) (R : Hex.GraphIso.Nauty.Sparse.Rows n)
    (sr : Nat) : Mem 64 → Prop := fun m =>
  ∃ (nde nv : Int) (lens vv dv ev : Nat → Int), CanonRowsI R sr vv dv ev ∧
    R.offsets.size = n + 1 ∧ SgBounds c L n R.neighbors.size ∧
    (cell 8 c nde ⋆ cell 8 (c + 8) (ptr L.v) ⋆ cell 4 (c + 16) nv ⋆ Owned 4 (c + 20) ⋆
      cell 8 (c + 24) (ptr L.d) ⋆ cell 8 (c + 32) (ptr L.e) ⋆ cell 8 (c + 40) 0 ⋆
      CellsAt 8 (c + 48) lens 4 ⋆
      CellsAt 8 L.v vv n ⋆ CellsAt 4 L.d dv n ⋆ CellsAt 4 L.e ev R.neighbors.size) m

/-- `canong` as `sparse_main`'s `SG_INIT` leaves it: zero bytes, except `nde` (+0) and `nv` with
its pad (+16), which `main` leaves as stack junk (`init_sg` writes them without reading them). -/
def SgInitAt (c : BitVec 64) : Mem 64 → Prop :=
  Owned 8 c ⋆ (Zeros 8 (c + 8) ⋆ (Owned 8 (c + 16) ⋆ Zeros 56 (c + 24)))

/-- What `updatecan_sg` needs of `lab` and `sr`: the rewritten rows fit the store's edge array
(Clight `sparseOps.Fits`). -/
def startRows {n : Nat} (g : Hex.GraphIso.Nauty.Sparse.Graph n) (lab : Array Nat) (s b0 : Nat) :
    Nat → Nat
  | 0 => b0
  | k + 1 => startRows g lab s b0 k + g.degree lab[s + k]!

def Fits {n : Nat} (G : Hex.SparseGraph n) (R : Hex.GraphIso.Nauty.Sparse.Rows n)
    (lab : Array Nat) (sr : Nat) : Prop :=
  startRows (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) lab sr (baseRows R sr) (n - sr) ≤
    R.neighbors.size

/-- The facts about a labelling the procedures need: a permutation of `0 .. n-1`. -/
structure LabOk (n : Nat) (lab : Array Nat) : Prop where
  size : lab.size = n
  small : ∀ j < n, lab[j]! < n
  surj : ∀ p < n, ∃ j < n, lab[j]! = p

/-- Common size facts (`n`, `M`). -/
structure NM (n M : Nat) : Prop where
  n0 : 0 < n
  nlt : n < 1073741824
  nM : n ≤ 64 * M
  M0 : 0 < M
  Mlt : M < 33554432

/-! ## The contracts -/

/-- `isautom_sg(g, perm, digraph = 0, m, n)`. -/
def IsautomSgC (entry : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (pp : BitVec 64) (perm : Array Nat) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop)
    (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call isautomSgD (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆
        (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))) ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = pp ∧
      t.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      perm.size = n ∧ (∀ x < n, perm[x]! < n) ∧ NM n M)
    (fun os t os' s => os' = os ∧
      SysV.Ret isautomSgD (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆
        (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))) ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 =
        (if Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm then 1#32 else 0#32))

/-- `testcanlab_sg(g, canong, lab, &samerows, m, n)`: every row of the store meaningful. -/
def TestcanlabSgC (entry : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (c : BitVec 64) (cl : SgLoc)
    (lab : Array Nat) (pl psr : BitVec 64) (sv : Int) (M : Nat) (snSz sn : Int)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call testcanlabSgD (SgAt sg L G ⋆ (CanonSgAt c cl Rw n ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R))))))
        ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = c ∧ t.regs.rdx.toBitVec = pl ∧
      t.regs.rcx.toBitVec = psr ∧ t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      LabOk n lab ∧ Rw.neighbors.size = G.neighbors.size ∧ NM n M)
    (fun os t os' s => os' = os ∧
      SysV.Ret testcanlabSgD (SgAt sg L G ⋆ (CanonSgAt c cl Rw n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
        (cell 4 psr ((Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab).2 : Int) ⋆
          (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))))) ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofInt 32 (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab).1)

/-- `updatecan_sg(g, canong, lab, samerows, m, n)`: the store's first `samerows` rows are kept,
the rest rewritten; afterwards all `n` rows are meaningful. -/
def UpdatecanSgC (entry : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (c : BitVec 64) (cl : SgLoc)
    (lab : Array Nat) (pl : BitVec 64) (samerows M : Nat) (snSz sn : Int)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call updatecanSgD (SgAt sg L G ⋆ (CanonSgAt c cl Rw samerows ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R))))) ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = c ∧ t.regs.rdx.toBitVec = pl ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 samerows ∧
      t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      LabOk n lab ∧ samerows ≤ n ∧ Rw.neighbors.size = G.neighbors.size ∧
      Fits G Rw lab samerows ∧ NM n M)
    (fun os t os' s => os' = os ∧
      SysV.Ret updatecanSgD (SgAt sg L G ⋆
        (CanonSgAt c cl (Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph G) Rw lab samerows) n ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R))))) ra t s)

/-- What `refine_sg` reads and writes (the sparse `RefineMem`): the graph, `lab`, `ptn`,
`*numcells`, `count` (unused scratch), `active`, nausparse.c's statics. -/
def RefineMemS {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (M : Nat)
    (pl pp pnc pcnt pact : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (snSz sn : Int) : Mem 64 → Prop :=
  SgAt sg L G ⋆ CellsAt 4 pl (arrInt lab) n ⋆ CellsAt 4 pp (arrInt ptn) n ⋆
    cell 4 pnc numcells ⋆ Owned (4 * n) pcnt ⋆ SetAt pact M active ⋆ NausparseAt snSz sn

/-- The facts `refine_sg` needs beyond `RefinePre` (Clight `refineSgSpec`'s pre): `lab` a
permutation, every active position starts a cell, at most `numcells` of them. -/
structure SRefinePre (n level : Nat) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) :
    Prop where
  perm : lab.toList.Perm (List.range n)
  starts : ∀ v, active.mem v = true → v = 0 ∨ ptn[v - 1]! ≤ level
  card : active.card ≤ numcells

/-- **`refine_sg(g, lab, ptn, level, numcells, count, active, code, m, n)`** (both the `refine`
and `refine1` slots): memory goes to `Sparse.refine (.ofGraph G) level lab ptn active numcells`
(fresh scratch), whose code is stored at `code`. Reads nausparse.c's `bit[]` from `.rodata`.
`lab` does not wrap and is not near address 0 (`sortindirect` on `lab` needs it). -/
def RefineSgC (entry : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (M : Nat) (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64)
    (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) (snSz sn : Int)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t =>
      SysV.Call refineSgD (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
        (RefineMemS G sg L M pl pp pnc pcnt pact lab ptn active numcells snSz sn ⋆
          Owned 4 pcode ⋆ HeapS ⋆ R)) ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.r8.toBitVec = pnc ∧ t.regs.r9.toBitVec = pcnt ∧
      RomInv sparseImage.romMem sparseBit 512 t ∧
      RefinePre n M level lab ptn numcells ∧ SRefinePre n level lab ptn active numcells ∧
      4 ≤ pl.toNat ∧ pl.toNat + 4 * n ≤ 2 ^ 47)
    (fun os t os' s =>
      let r := Hex.GraphIso.Nauty.Sparse.refine (.ofGraph G) level lab ptn active numcells
      os' = os ∧
      SysV.Ret refineSgD (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
        (RefineMemS G sg L M pl pp pnc pcnt pact r.lab r.ptn r.active r.numcells snSz sn ⋆
          cell 4 pcode r.longcode ⋆ HeapS ⋆ R)) ra t s ∧
      RomInv sparseImage.romMem sparseBit 512 s)

/-- `cheapautom_sg(ptn, level, digraph = 0, n)`: HexGraphIso's shared `cheapautom` (the sparse
policy's `cheapCheck` is the dense one). A leaf without a frame. -/
def CheapautomSgC (entry : Int64) (ptn : Array Nat) (level n : Nat) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call cheapautomSgD (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t ∧
      t.regs.rdi.toBitVec = p ∧ t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      ptn.size = n ∧ (∀ x < n, ptn[x]! < 2^31) ∧ ptn[n - 1]! ≤ level ∧
      n < 2^30 ∧ level < 2^31)
    (fun os t os' s => os' = os ∧ SysV.Ret cheapautomSgD (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 =
        (if Hex.GraphIso.Nauty.cheapautom ptn level n then 1#32 else 0#32) ∧
      s.dmem = t.dmem)

/-- `targetcell_sg`'s memory (the dense `TArgs` with the sparse graph and statics). -/
def TArgsS {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆ (ArgInt (r + 24) n ⋆
    (SgAt sg L G ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R))))))

/-- `targetcell_sg(g, lab, ptn, level, tc_level, digraph, hint, m, n)` (`bestcell_sg` inlined):
HexGraphIso's uncached `Sparse.targetcell`. -/
def TargetcellSgC (entry : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int)
    (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t =>
      SysV.Call targetcellSgD
        (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R) ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = lab ∧ t.regs.rdx.toBitVec = ptn ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tcLevel ∧
      TBounds n M level tcLevel hint)
    (fun os t os' s => os' = os ∧
      SysV.Ret targetcellSgD
        (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R) ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32
        (Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint))

/-- `init_sg`'s five stack arguments `active`, `options`, `&initstatus`, `m`, `n`. -/
def InitArgs (r : BitVec 64) (pact popt pst : BitVec 64) (M n : Nat) : Mem 64 → Prop :=
  cell 8 (r + 8) (ptr pact) ⋆ cell 8 (r + 16) (ptr popt) ⋆ cell 8 (r + 24) (ptr pst) ⋆
    StackInt (r + 32) M ⋆ StackInt (r + 40) n

/-- **`init_sg(g_arg, &g, canong_arg, &canong, lab, ptn, active, options, &initstatus, m, n)`**
with `options->getcanon = 1` (`popt` the options block, whose first `int` it reads): allocates
`canong`'s arrays (`SG_ALLOC(*sh, nv, nde)`), sets `nv`, `nde`, and `*initstatus = 0`. The
store is the blank one, no row meaningful. `*gout`/`*hout` are not written. -/
def InitSgC (entry : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (pgo c pco pl pp pact popt pst : BitVec 64) (M : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t =>
      SysV.Call initSgD (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
        (SgAt sg L G ⋆ (SgInitAt c ⋆ (cell 4 popt 1 ⋆ (Owned 4 pst ⋆ (HeapS ⋆ R)))))) ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = pgo ∧ t.regs.rdx.toBitVec = c ∧
      t.regs.rcx.toBitVec = pco ∧ t.regs.r8.toBitVec = pl ∧ t.regs.r9.toBitVec = pp ∧
      c.toNat + 80 ≤ 2 ^ 47 ∧ NM n M)
    (fun os t os' s => os' = os ∧
      ∃ cl : SgLoc,
        SysV.Ret initSgD (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
          (SgAt sg L G ⋆ (CanonSgAt c cl (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)) 0 ⋆
            (cell 4 popt 1 ⋆ (cell 4 pst 0 ⋆ (HeapS ⋆ R)))))) ra t s)

/-- `nausparse_freedyn()` (called by `nauty()` only when `n ≥ 320`): every pair, `snwork`
included, becomes `(NULL, 0)` (`NausparseAt 0 0`; the stamps are unchanged); the old blocks go
to the heap (`free` is a no-op). The caller hands over the workspace block `W` (`AutosAt`). -/
def NausparseFreedynC (entry : Int64) (snSz sn : Int) (W R : Mem 64 → Prop) (ra : Int64) :
    Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call nausparseFreedynD (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ R))) ra t)
    (fun os t os' s => os' = os ∧
      SysV.Ret nausparseFreedynD (NausparseAt 0 0 ⋆ (HeapS ⋆ R)) ra t s)

/-- `nausparse_check(WORDSIZE, m, n, NAUTYVERSIONID)`: returns, changing nothing, when
`wordsize = 64` and `version > 0x7273` (the error path calls `fwrite`/`exit`). -/
def NausparseCheckC (entry : Int64) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call nausparseCheckD R ra t ∧ t.regs.rdi.toBitVec.setWidth 32 = 64#32 ∧
      t.regs.rcx.toBitVec.setWidth 32 = 0x7274#32)
    (fun os t os' s => os' = os ∧ SysV.Ret nausparseCheckD R ra t s ∧ s.dmem = t.dmem ∧
      s.rom = t.rom)

/-! ## The bundle -/

/-- **The sparse dispatch bundle**: the contracts of the procedures the search calls through
nauty.c's dispatch slots, at the entries `dispatch_sparse` holds (`0x4140a0`: isautom_sg,
testcanlab_sg, updatecan_sg, refine_sg, refine_sg, cheapautom_sg, t3s_targetcell (track 3;
gcc's targetcell_sg at `0x409610` is its fallback), nausparse_freedyn, nausparse_check, init_sg,
NULL), for every argument; `UA` is the user hook's
contract (`emit_generator` at `0x402030`). Both refinement slots hold `refine_sg`, so there is
one refinement contract (`dR = refineSgD`). `nauty()` itself calls `init`, `check`, `freedyn`
and the final `updatecan`; they are in the bundle too (unlike the dense one, where
`init = NULL`). -/
structure SparseDispatchBundle (UA : Prop) : Prop where
  isautom : ∀ {n : Nat} (G : Hex.SparseGraph n) sg L pp perm M snSz sn R ra,
    IsautomSgC (Int64.ofInt isautomSgA) G sg L pp perm M snSz sn R ra
  testcanlab : ∀ {n : Nat} (G : Hex.SparseGraph n) sg L Rw c cl lab pl psr sv M snSz sn R ra,
    TestcanlabSgC (Int64.ofInt testcanlabSgA) G sg L Rw c cl lab pl psr sv M snSz sn R ra
  updatecan : ∀ {n : Nat} (G : Hex.SparseGraph n) sg L Rw c cl lab pl samerows M snSz sn R ra,
    UpdatecanSgC (Int64.ofInt updatecanSgA) G sg L Rw c cl lab pl samerows M snSz sn R ra
  refine : ∀ {n : Nat} (G : Hex.SparseGraph n) sg L M pl pp level pnc pcnt pact pcode lab ptn
      active numcells snSz sn R ra,
    RefineSgC (Int64.ofInt refineSgA) G sg L M pl pp level pnc pcnt pact pcode lab ptn active
      numcells snSz sn R ra
  cheapautom : ∀ ptn level n p R ra, CheapautomSgC (Int64.ofInt cheapautomSgA) ptn level n p R ra
  targetcell : ∀ {n : Nat} (G : Hex.SparseGraph n) sg L lab ptn labv ptnv level tcLevel hint M
      snSz sn R ra,
    TargetcellSgC (Int64.ofInt targetcellSgA) G sg L lab ptn labv ptnv level tcLevel hint M snSz
      sn R ra
  init : ∀ {n : Nat} (G : Hex.SparseGraph n) sg L pgo c pco pl pp pact popt pst M R ra,
    InitSgC (Int64.ofInt initSgA) G sg L pgo c pco pl pp pact popt pst M R ra
  freedyn : ∀ snSz sn W R ra, NausparseFreedynC (Int64.ofInt nausparseFreedynA) snSz sn W R ra
  check : ∀ R ra, NausparseCheckC (Int64.ofInt nausparseCheckA) R ra
  userautom : UA

/-! ## The node precondition (Clight `sparseNodeOk`) -/

open Hex.GraphIso.Nauty.Sparse (State) in
/-- The sparse node precondition with nauty.c's active set (Clight `sparseNodeOk`, verbatim),
plus the ghost scratch's bound (`Scratch.Bounded`, which `refineWith_refine` needs). -/
def sparseNodeOk {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (first : Bool)
    (level nc : Nat) (st : State n) : Prop :=
  NautyVerified.Spec.SearchInf.SparseNodeOk G first level nc st ∧
    Track4.NautyState.ActiveOk st.ptn level nc st.active ∧
    Hex.GraphIso.Nauty.Sparse.Scratch.Bounded n st.canong.scratch

/-- HexGraphIso's sparse node at `level`, as nauty.c runs it (`hexNodeG` at the sparse
policy). -/
abbrev hexNodeS {n : Nat} (first : Bool) (g : Hex.GraphIso.Nauty.Sparse.Graph n)
    (level numcells : Nat) (st : Hex.GraphIso.Nauty.Sparse.State n) :
    Hex.GraphIso.Nauty.Exit × Hex.GraphIso.Nauty.Sparse.State n :=
  Hex.GraphIso.Nauty.Generic.node first g nautyInf 100 (nodeFuel n level) level numcells st

end Track4.SparseDispatch
