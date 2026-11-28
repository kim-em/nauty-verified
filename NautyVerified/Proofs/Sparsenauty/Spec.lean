import NautyVerified.Proofs.Dispatch.Sparse
import NautyVerified.Proofs.Top.Head
import NautyVerified.Proofs.Top.Globals
import NautyVerified.Proofs.Sparsenauty.Syntax

/-!
# What the sparse harness needs from `sparsenauty`, and what `sparsenauty` needs from `nauty`

`sparsenautySpec G gens gl bg bl bp bo bst bc`: `sparse_main` calls
`sparsenauty(&sg, lab, ptn, orbits, &options, &stats, &canong)` with

- memory equal to the sparse program's initial memory except in the
  `options` global (`OptionsAt`: `DEFAULTOPTIONS_SPARSEGRAPH` with `getcanon`,
  no default partition, the harness's `emit_generator` and the dummy
  `outfile`) and in blocks the harness allocated since;
- `sg` holding `G`'s graph (`sparseGraphRep`: the `sparsegraph` struct at `bg`
  with its `v`, `d` and `e` arrays at `gl`, the edge array readable at its
  start, the struct freeable);
- `lab`, `ptn` holding HexGraphIso's sparse initial partition of `G`
  (`partOf G`), `ptn` as the harness builds it (`harnessPtn`);
- `orbits` and the `statsblk` `stats` writable, and `canong` as `SG_INIT`
  leaves it, freeable (`sparseCanonPre`).

Afterwards the trace writes the generators `gens`, in order, and reads
nothing (`Emits`); memory holds HexGraphIso's sparse result
`Nauty.Sparse.runColored G`: the canonical labelling in `lab`, the orbits in
`orbits`, the canonical rows in `canong` (`sparseCanonRep` with all `n` rows
meaningful, in `updatecan`'s unsorted order), and the counters in `stats`;
the `sg` and `canong` structs stay freeable (`sparse_main`'s `return` frees
them).

`SameResult G rs`: the fields of the search state `rs` that `sparse_main`
writes, after the last `updatecan`, are `runColored G`'s; `nautySpecG`
describes `nauty()`'s result as such a state.
-/

namespace NautyVerified.Proofs.Sparsenauty

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search (FieldAt Emits gensWords)
open NautyVerified.Proofs.Alloc (DynAt)
open NautyVerified.Proofs.Dispatch (sparseRep sparseGraphRep sparseCanonRep sparseCanonPre Arrs)
open NautyVerified.Proofs.Top (OptionsAtG sparseProg nullArg)
open Hex.GraphIso Hex.GraphIso.Nauty

attribute [local instance] NautyEnv.sparse

namespace Block
def options : block := PArith.BinPos.Pos.of_nat 126
def emitGenerator : block := PArith.BinPos.Pos.of_nat 215
def dummyfile : block := PArith.BinPos.Pos.of_nat 294
def main : block := PArith.BinPos.Pos.of_nat 85
def sparsenauty : block := PArith.BinPos.Pos.of_nat 26
def nvRead : block := PArith.BinPos.Pos.of_nat 349
def nvWrite : block := PArith.BinPos.Pos.of_nat 1
def dispatchSparse : block := PArith.BinPos.Pos.of_nat 316
end Block

kernel_rfl find_options :
  Genv.find_symbol sparseGe.genv_genv sparse.id.«sparse_main:options» = some Block.options
kernel_rfl find_emitGenerator :
  Genv.find_symbol sparseGe.genv_genv sparse.id.«sparse_main:emit_generator» = some Block.emitGenerator
kernel_rfl find_dummyfile :
  Genv.find_symbol sparseGe.genv_genv sparse.id.«sparse_main:dummyfile» = some Block.dummyfile
kernel_rfl find_main : Genv.find_symbol sparseGe.genv_genv sparse.id.main = some Block.main
kernel_rfl find_sparsenauty :
  Genv.find_symbol sparseGe.genv_genv sparse.id.sparsenauty = some Block.sparsenauty
kernel_rfl find_nvRead : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_read = some Block.nvRead
kernel_rfl find_nvWrite : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_write = some Block.nvWrite
kernel_rfl find_dispatchSparse :
  Genv.find_symbol sparseGe.genv_genv sparse.id.dispatch_sparse = some Block.dispatchSparse
kernel_rfl funct_sparsenauty :
  Genv.find_funct_ptr sparseGe.genv_genv Block.sparsenauty = some (.Internal sparse.fn.sparsenauty)
kernel_rfl funct_main :
  Genv.find_funct_ptr sparseGe.genv_genv Block.main = some (.Internal sparse.fn.main)

/-- The sparse harness's `options` global as `main` leaves it. -/
abbrev OptionsAt (m : mem) : Prop :=
  OptionsAtG m Block.options Block.dummyfile Block.emitGenerator Block.dispatchSparse

/-- HexGraphIso's sparse initial partition of `G`, as `runColored` computes it. -/
abbrev partOf {n k : Nat} (G : Sparse.Colored n k) : Array Nat × List Nat :=
  Nauty.Sparse.initialPartitionWith n k G.coloring.cells.toArray Fin.val

/-- The graph `sparsenauty` and `nauty` see. -/
abbrev graphOf {n k : Nat} (G : Sparse.Colored n k) : Nauty.Sparse.Graph n :=
  .ofGraph G.graph

/-- The caller's blocks: the graph's and the arrays. -/
abbrev callerBlocks (gl : Arrs) (bg bl bp bo bst bc : block) : List block :=
  sparseRep.graphBlocks gl bg ++ [bl, bp, bo, bst, bc]

/-- `sparsenauty(&sg, lab, ptn, orbits, &options, &stats, &canong)` as
`sparse_main` calls it on the coloured sparse graph `G`. -/
def sparsenautySpec {n k : Nat} (G : Sparse.Colored n k) (gens : List (Array Nat)) (gl : Arrs)
    (bg bl bp bo bst bc : block) : FunSpec where
  pre args m := args = [.Vptr bg Ptrofs.zero, .Vptr bl Ptrofs.zero, .Vptr bp Ptrofs.zero,
      .Vptr bo Ptrofs.zero, .Vptr Block.options Ptrofs.zero, .Vptr bst Ptrofs.zero,
      .Vptr bc Ptrofs.zero] ∧
    (∃ m₀, Genv.init_mem sparseProg = some m₀ ∧
      Unch m₀ m (fun z => z = Block.options ∨ ¬ Mem.valid_block m₀ z) ∧
      (∀ z, Mem.valid_block m₀ z → Mem.valid_block m z) ∧
      ∀ z ∈ callerBlocks gl bg bl bp bo bst bc, ¬ Mem.valid_block m₀ z ∧ Mem.valid_block m z) ∧
    OptionsAt m ∧
    sparseGraphRep m gl bg Ptrofs.zero (graphOf G) ∧ 4 * G.graph.neighbors.size < 2 ^ 62 ∧
    ArrayAt m .Mint32 bl 0 (ints (partOf G).1) n ∧
    ArrayAt m .Mint32 bp 0 (ints (Harness.harnessPtn n (partOf G).2)) n ∧
    (∃ v, ArrayAt m .Mint32 bo 0 v n) ∧
    sparseCanonPre m bc Ptrofs.zero ∧ Mem.perm m bc (zOfInt 0) .Cur .Nonempty ∧
    Mem.range_perm m bst (zOfInt 0) (zOfInt 88) .Cur .Freeable ∧
    (callerBlocks gl bg bl bp bo bst bc).Pairwise (· ≠ ·) ∧
    0 < n ∧ n ≤ 65536
  post _ m t _ m' :=
    let r := Nauty.Sparse.runColored G
    Emits t (gensWords gens n) ∧
    ArrayAt m' .Mint32 bl 0 (ints r.canonlab) n ∧
    ArrayAt m' .Mint32 bo 0 (ints r.orbits) n ∧
    (∃ cl, sparseCanonRep m' cl bc Ptrofs.zero r.canong.toRows n) ∧
    FieldAt m' .Mint32 bst 12 (.Vint (ir r.numorbits)) ∧
    FieldAt m' .Mint32 bst 16 (.Vint (ir r.numgenerators)) ∧
    FieldAt m' .Mint32 bst 20 (.Vint (ir 0)) ∧
    FieldAt m' .Mint64 bst 24 (.Vlong (lr r.numnodes)) ∧
    FieldAt m' .Mint64 bst 32 (.Vlong (lr r.numbadleaves)) ∧
    FieldAt m' .Mint32 bst 40 (.Vint (ir r.maxlevel)) ∧
    FieldAt m' .Mint64 bst 48 (.Vlong (lr r.tctotal)) ∧
    FieldAt m' .Mint64 bst 56 (.Vlong (lr r.canupdates)) ∧
    Mem.range_perm m' bst (zOfInt 0) (zOfInt 88) .Cur .Freeable ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧ Dispatch.Free80 m' bg

/-- The fields of a final search state that `sparse_main` writes agree with
`runColored`'s, after the last `updatecan`. -/
structure SameResult {n k : Nat} (G : Sparse.Colored n k) (rs : Nauty.Sparse.State n) : Prop where
  canonlab : rs.canonlab = (Nauty.Sparse.runColored G).canonlab
  orbits : rs.orbits = (Nauty.Sparse.runColored G).orbits
  rows : Nauty.Sparse.updatecan (graphOf G) rs.canong.toRows rs.canonlab rs.samerows =
    (Nauty.Sparse.runColored G).canong.toRows
  numorbits : rs.numorbits = (Nauty.Sparse.runColored G).numorbits
  numgenerators : rs.numgenerators = (Nauty.Sparse.runColored G).numgenerators
  numnodes : rs.numnodes = (Nauty.Sparse.runColored G).numnodes
  numbadleaves : rs.numbadleaves = (Nauty.Sparse.runColored G).numbadleaves
  maxlevel : rs.maxlevel = (Nauty.Sparse.runColored G).maxlevel
  tctotal : rs.tctotal = (Nauty.Sparse.runColored G).tctotal
  canupdates : rs.canupdates = (Nauty.Sparse.runColored G).canupdates

/-- HexGraphIso's own final state has `runColored`'s result. -/
theorem sameResult_run {n k : Nat} (G : Sparse.Colored n k) :
    SameResult G (Nauty.Sparse.runState (graphOf G) (partOf G).1 (partOf G).2).2 := by
  have h : Nauty.Sparse.runColored G =
      Nauty.Sparse.finish (graphOf G) (Nauty.Sparse.runState (graphOf G) (partOf G).1 (partOf G).2).2 :=
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h] <;> rfl

end NautyVerified.Proofs.Sparsenauty
