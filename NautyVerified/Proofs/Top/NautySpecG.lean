import NautyVerified.Proofs.Top.Spec
import NautyVerified.Proofs.Top.Globals
import NautyVerified.Proofs.Top.NautyRoot

/-!
# What a caller gives `nauty()`, for any dispatch procedures

`nautySpecG D G gl lab0 ends c0 gens M bopt bout bua bdg bg bl bp bo bst bc capD bD`:
the call `nauty(g, lab, ptn, NULL, orbits, options, stats, ws, 2 * 500 * m, m, n,
canong)` of `densenauty` and `sparsenauty`, for the dispatch procedures `D`, the
graph `G` (through `D.GraphRep`, at `bg` and `gl`), the options at `bopt`
(`OptionsAtG`, with `outfile`, `userautomproc` and `dispatch` pointing at
`bout`, `bua` and `bdg`), `canong` before `init` (`D.CanonPre`) and the
workspace pair of `D` holding `capD` words at `bD`. The memory differs from
the program's initial memory `m₀` (`TopInitG`) only at the options, the
workspace pair and new blocks. The result is HexGraphIso's search for the
policy `P` from the root state `rootG lab0 ends c0`: the canonical labelling,
the orbits, the store after the last `updatecan` (none of its blocks the
options block, which `sparsenauty` writes after the call), the statistics, and
the graph, still represented at `bg` (`sparse_main` holds the graph's and the
store's structs as locals that its `return` frees; the sparse `GraphRep` and
`CanonRep` carry their permissions).

`TopInitG D bopt bout bua bdg m₀` collects what `nauty()` reads of the initial
memory besides nauty.c's and nautil.c's statics (`NautyInitG`): the program's
dispatch vector at `bdg`, the permissions of the procedures it calls, and the
validity and separation of the globals.

`TopLawsG D`: the facts about `D`'s store representation `nauty()` needs beyond
`DispatchRep`: `CanonPre` depends on `canong`'s block only, with `init = NULL`
the store is `canong`'s block alone, and after `init` the store's blocks are
distinct and none of the procedures' scratch blocks in use.
-/

namespace NautyVerified.Proofs.Top

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Alloc (DynAt)
open NautyVerified.Proofs.Dispatch (Ops DispatchRep DispatchC)
open Hex.GraphIso.Nauty

section Generic

variable {ge : genv} [E : NautyEnv ge] [T : TopEnv ge] {O : Ops} {n : Nat}

/-- nauty's root search state (`SearchInf.initialC`) with the store `c`. -/
def rootG {κ : Type} (lab0 : Array Nat) (ends : List Nat) (c : κ) : SearchState n κ :=
  { SearchInf.initialC n lab0 ends with canong := c }

/-- The blocks of the procedures and callbacks `nauty()` calls or reads through a
pointer, besides `init`. -/
def fnsG (D : DispatchRep ge O) (bout bua : block) : List block :=
  [D.refine, D.refine1, D.updatecan, D.targetcell, D.cheapautom, D.check, D.freedyn, bout, bua]

/-- A block `nauty()` only reads through a pointer: it has a permission at its
start in `m₀`, and is none of the blocks `nauty()` or its caller may write, nor
one of `D`'s globals (which the search's frames let change). -/
structure ReadOnlyG (D : DispatchRep ge O) (bopt : block) (m₀ : mem) (b : block) : Prop where
  perm : Mem.perm m₀ b (zOfInt 0) .Cur .Nonempty
  env : b ∉ E.blocks
  wglobs : b ∉ D.wglobs
  opt : b ≠ bopt
  wsP : b ≠ D.wsP
  wsS : b ≠ D.wsS
  globs : b ∉ D.globs

set_option maxRecDepth 20000 in
/-- What `nauty()` reads of the program's initial memory `m₀`. -/
structure TopInitG (D : DispatchRep ge O) (bopt bout bua bdg : block) (m₀ : mem) : Prop where
  nauty : NautyInitG m₀
  envValid : ∀ z ∈ E.blocks, Mem.valid_block m₀ z
  globsValid : ∀ z ∈ D.globs, Mem.valid_block m₀ z
  ext : [bopt, bout, bua, bdg].Pairwise (· ≠ ·)
  extValid : ∀ z ∈ [bopt, bout, bua, bdg], Mem.valid_block m₀ z
  extEnv : ∀ z ∈ [bopt, bout, bua, bdg], z ∉ E.blocks ∧ z ∉ D.globs
  dvec : ∀ (i : Nat) (hi : i < 11), Mem.load .Mint64 m₀ bdg (zOfInt (8 * (i : Int))) =
    some ((dispatchSrcG D)[i]'(by rw [dispatchSrcG_length]; exact hi))
  dvecR : Mem.range_perm m₀ bdg (zOfInt 0) (zOfInt 88) .Cur .Readable
  fns : ∀ b ∈ fnsG D bout bua, ReadOnlyG D bopt m₀ b
  initp : ∀ b o, D.init = .Vptr b o → ReadOnlyG D bopt m₀ b

/-- The facts about `D`'s store representation `nauty()` needs beyond `DispatchRep`. -/
structure TopLawsG (D : DispatchRep ge O) : Prop where
  /-- `canong` before `init` depends on `canong`'s block only. -/
  pre_unch : ∀ {m m' : mem} {W : block → Prop} {bc : block} {cofs : ptrofs} {M n : Nat},
    D.CanonPre m bc cofs M n → Unch m m' W → ¬ W bc → D.CanonPre m' bc cofs M n
  /-- With `init = NULL`, the store is `canong`'s block alone. -/
  null_blocks : D.init = Vnullptr → ∀ cl bc, D.canonBlocks cl bc = [bc]
  /-- After `init`, the store's blocks are distinct and none of the scratch blocks. -/
  init_blocks : D.init ≠ Vnullptr → ∀ {n : Nat} {m : mem} {cl : D.CLoc} {bc : block} {cofs : ptrofs}
    {M : Nat} {c : O.Store n}, D.CanonRep m cl bc cofs M c 0 →
    (D.canonBlocks cl bc).Pairwise (· ≠ ·) ∧ ∀ z ∈ D.canonBlocks cl bc, ¬ D.IsWork m z

variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]

set_option maxRecDepth 20000 in
/-- `nauty()` as `densenauty` and `sparsenauty` call it, for the dispatch `D`. -/
def nautySpecG (D : DispatchRep ge O) (G : O.Gr n) (gl : D.GLoc) (lab0 : Array Nat)
    (ends : List Nat) (c0 : O.Canon n) (gens : List (Array Nat)) (M : Nat)
    (bopt bout bua bdg bg bl bp bo bst bc : block) (capD : Nat) (bD : block) : FunSpec where
  pre args m := args = [.Vptr bg Ptrofs.zero, .Vptr bl Ptrofs.zero, .Vptr bp Ptrofs.zero, nullArg,
      .Vptr bo Ptrofs.zero, .Vptr bopt Ptrofs.zero, .Vptr bst Ptrofs.zero,
      .Vptr bD Ptrofs.zero, .Vint (ir (2 * 500 * M)), .Vint (ir M), .Vint (ir n),
      .Vptr bc Ptrofs.zero] ∧
    (∃ m₀, TopInitG D bopt bout bua bdg m₀ ∧
      Unch m₀ m (fun z => z = bopt ∨ z = D.wsP ∨ z = D.wsS ∨ ¬ Mem.valid_block m₀ z) ∧
      (∀ z, Mem.valid_block m₀ z → Mem.valid_block m z) ∧
      (∀ z ∈ D.graphBlocks gl bg ++ [bl, bp, bo, bst, bc],
        ¬ Mem.valid_block m₀ z ∧ Mem.valid_block m z) ∧
      ¬ Mem.valid_block m₀ bD ∧ bD ∉ D.graphBlocks gl bg ++ [bl, bp, bo, bst, bc]) ∧
    D.Work m ∧ (∀ z, ¬ D.IsWork m z) ∧ D.Tables m ∧
    DynAt m D.wsP D.wsS 8 capD bD ∧ 2 * 500 * M ≤ capD ∧ Alloc.Zeros m bD (8 * capD) ∧
    OptionsAtG m bopt bout bua bdg ∧
    D.GraphRep m gl bg Ptrofs.zero G M ∧ O.GraphOk G ∧
    ArrayAt m .Mint32 bl 0 (ints lab0) n ∧
    ArrayAt m .Mint32 bp 0 (ints (Harness.harnessPtn n ends)) n ∧
    (∃ v, ArrayAt m .Mint32 bo 0 v n) ∧
    D.CanonPre m bc Ptrofs.zero M n ∧ Mem.perm m bc (zOfInt 0) .Cur .Nonempty ∧
    Mem.range_perm m bst (zOfInt 0) (zOfInt 88) .Cur .Freeable ∧
    (D.graphBlocks gl bg ++ [bl, bp, bo, bst, bc]).Pairwise (· ≠ ·) ∧
    0 < n ∧ n ≤ 65536 ∧ 0 < M ∧ n ≤ 64 * M ∧ M ≤ 1024
  post _ m t _ m' :=
    let r := hexNodeG true G 1 ends.length (rootG lab0 ends c0)
    Emits t (gensWords gens n) ∧
    ArrayAt m' .Mint32 bl 0 (ints r.2.canonlab) n ∧
    ArrayAt m' .Mint32 bo 0 (ints r.2.orbits) n ∧
    (∃ cl, D.CanonRep m' cl bc Ptrofs.zero M
      (O.updatecan G (O.rows r.2.canong) r.2.canonlab r.2.samerows) n ∧
      ∀ z ∈ D.canonBlocks cl bc, z ≠ bopt) ∧
    FieldAt m' .Mint32 bst 12 (.Vint (ir r.2.numorbits)) ∧
    FieldAt m' .Mint32 bst 16 (.Vint (ir r.2.numgenerators)) ∧
    FieldAt m' .Mint32 bst 20 (.Vint (ir 0)) ∧
    FieldAt m' .Mint64 bst 24 (.Vlong (lr r.2.numnodes)) ∧
    FieldAt m' .Mint64 bst 32 (.Vlong (lr r.2.numbadleaves)) ∧
    FieldAt m' .Mint32 bst 40 (.Vint (ir r.2.maxlevel)) ∧
    FieldAt m' .Mint64 bst 48 (.Vlong (lr r.2.tctotal)) ∧
    FieldAt m' .Mint64 bst 56 (.Vlong (lr r.2.canupdates)) ∧
    Mem.range_perm m' bst (zOfInt 0) (zOfInt 88) .Cur .Freeable ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    Mem.valid_access m' .Mint32 bopt (zOfInt 4) .Writable ∧
    D.GraphRep m' gl bg Ptrofs.zero G M

end Generic

end NautyVerified.Proofs.Top
