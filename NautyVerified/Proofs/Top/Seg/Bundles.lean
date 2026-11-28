import NautyVerified.Proofs.Top.NautySpecG
import NautyVerified.Proofs.Top.NautyEntry
import NautyVerified.Proofs.Top.NautyFree
import NautyVerified.Proofs.Top.NautyPost
import NautyVerified.Proofs.Top.NautyInit
import NautyVerified.Proofs.Top.Opts
import NautyVerified.Proofs.Top.Ptn
import NautyVerified.Proofs.Top.NautyStats
import NautyVerified.Proofs.Top.NautyOrbits
import NautyVerified.Proofs.Top.NautyWork
import NautyVerified.Proofs.Top.NautyTc
import NautyVerified.Proofs.Top.NautyAlloc
import NautyVerified.Proofs.Top.NautyMain
import NautyVerified.Proofs.Top.NautySizes
import NautyVerified.Proofs.Top.Head

/-!
# `nauty()` for any dispatch procedures, in five segments

`nauty()`'s body (`Top/NautySyntax.lean`) is a chain of stages, each a suffix
of the next. The proof of `nautySpecG` is cut at four of them:

- `SegA`: entry to `tInit` (the dispatch copy, sizes, `tMain`, the nine
  allocations, `tTc`, `tOpts`, `tPtn`); its end state is `BndB`.
- `SegB`: `tInit` to `tRoot` (`init`, the orbits, the statistics, the
  workspace); end state `BndC`.
- `SegC`: the root state `SearchAtG … (rootG lab0 ends c0) true false` from
  `BndC`, and the call of `firstpathnode0` (`wp_tRootG`); end state `BndD`.
- `SegD`: `tPost` up to `tFree` (`wp_tPostG`); end state `BndE`.
- `SegE`: `tFree` (`wp_tFreeG`) and `nautySpecG`'s postcondition (`topPost`).

Each segment is a `Prop` in continuation form: from its start bundle and a
continuation for its end bundle it gives the `Wp` of its first stage, for any
postcondition (`SegE`: for `topPost`). `nauty_satisfiesG_of` composes them.

The fixed data of one call is `TopIn` (the dispatch procedures, the classifier,
the policy link and laws, the emission, and `TopArgs`: graph, partition, store
and blocks); `TopHyps` collects the hypotheses of `nauty_satisfiesG` on it.
`TopCtx` is the precondition and the entry, `TopBlocks` what the blocks of the
caller, of `initstatus` and of the nine allocations satisfy. Each bundle after
`BndB` keeps the previous bundle (`prev`) at the memory it was established in,
with the frame since then, and adds the new facts at its own memory.
-/

namespace NautyVerified.Proofs.Top

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Alloc (DynAt Keep Zeros)
open NautyVerified.Proofs.Dispatch (Ops DispatchRep DispatchC)
open Hex.GraphIso.Nauty

section Generic

variable {ge : genv} [E : NautyEnv ge] [T : TopEnv ge] {O : Ops} {n : Nat}

/-- The arguments of `nauty()` as `densenauty` and `sparsenauty` call it. -/
structure TopArgs (D : DispatchC ge O) (n : Nat) where
  G : O.Gr n
  gl : D.GLoc
  lab0 : Array Nat
  ends : List Nat
  c0 : O.Canon n
  gens : List (Array Nat)
  M : Nat
  bopt : block
  bout : block
  bua : block
  bdg : block
  bg : block
  bl : block
  bp : block
  bo : block
  bst : block
  bc : block
  capD : Nat
  bD : block

namespace TopArgs

variable {D : DispatchC ge O} (a : TopArgs D n)

/-- The argument list. -/
abbrev args : List val :=
  [.Vptr a.bg Ptrofs.zero, .Vptr a.bl Ptrofs.zero, .Vptr a.bp Ptrofs.zero, nullArg,
    .Vptr a.bo Ptrofs.zero, .Vptr a.bopt Ptrofs.zero, .Vptr a.bst Ptrofs.zero,
    .Vptr a.bD Ptrofs.zero, .Vint (ir (2 * 500 * a.M)), .Vint (ir a.M), .Vint (ir n),
    .Vptr a.bc Ptrofs.zero]

/-- The temporaries on entry. -/
abbrev temps : temp_env :=
  nTempsG a.bg a.bl a.bp a.bo a.bopt a.bst a.bD a.bc (2 * 500 * a.M) a.M n

/-- The caller's blocks (the graph's representation, then the arrays). -/
abbrev caller : List block := D.graphBlocks a.gl a.bg ++ [a.bl, a.bp, a.bo, a.bst, a.bc]

/-- The external blocks: options, `outfile`, `userautomproc`, dispatch vector. -/
abbrev ext : List block := [a.bopt, a.bout, a.bua, a.bdg]

end TopArgs

variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]

/-- The fixed data of one `nauty()` call. -/
structure TopIn (ge : genv) [NautyEnv ge] (O : Ops) (n : Nat)
    [Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)] where
  D : DispatchC ge O
  a : TopArgs D n
  C : Classifier O
  L : PolicyLink O n
  Lw : NodeLaws L a.G
  Em : Bool → Nat → Nat → SearchState n (O.Canon n) → List Int

namespace TopIn

variable (I : TopIn ge O n)

/-- The specification. -/
abbrev spec : FunSpec :=
  nautySpecG I.D.toDispatchRep I.a.G I.a.gl I.a.lab0 I.a.ends I.a.c0 I.a.gens I.a.M I.a.bopt
    I.a.bout I.a.bua I.a.bdg I.a.bg I.a.bl I.a.bp I.a.bo I.a.bst I.a.bc I.a.capD I.a.bD

/-- The root state. -/
abbrev root : SearchState n (O.Canon n) := rootG I.a.lab0 I.a.ends I.a.c0

/-- HexGraphIso's run from the root. -/
abbrev run : Generic.Exit × SearchState n (O.Canon n) :=
  hexNodeG true I.a.G 1 I.a.ends.length I.root

end TopIn

/-- The hypotheses of `nauty_satisfiesG` on `I`. -/
structure TopHyps (xi : ExternalCalls) (I : TopIn ge O n) : Prop where
  off : EmLawOffG I.Em I.a.G
  first : EmLawFirstG I.Em I.a.G
  laws : TopLawsG I.D.toDispatchRep
  sort : I.a.ends.Pairwise (· < ·)
  lt : ∀ e ∈ I.a.ends, e < n
  last : n - 1 ∈ I.a.ends
  len : I.a.ends.length ≤ n
  blank : O.rows I.a.c0 = O.blank I.a.G
  inv : SInvG O I.a.G I.root
  ok : I.Lw.NodeOk true 1 I.a.ends.length I.root
  em : I.Em true 1 I.a.ends.length I.root = gensWords I.a.gens n
  cl : ∀ i < n, I.run.2.canonlab[i]! < n
  cs : ∀ u < n, ∃ i < n, I.run.2.canonlab[i]! = u
  fit : O.Fits I.a.G (O.rows I.run.2.canong) I.run.2.canonlab I.run.2.samerows
  aut : AutomCb xi I.a.bua

/-- `nautySpecG`'s precondition at the call memory `mE` with the initial memory
`m₀`, and the entry: `initstatus` at the fresh block `bI` of the entry memory
`m1`. -/
structure TopCtx (I : TopIn ge O n) (m₀ mE m1 : mem) (bI : block) : Prop where
  init : TopInitG I.D.toDispatchRep I.a.bopt I.a.bout I.a.bua I.a.bdg m₀
  u0 : Unch m₀ mE (fun z => z = I.a.bopt ∨ z = I.D.wsP ∨ z = I.D.wsS ∨ ¬ Mem.valid_block m₀ z)
  grow0 : ∀ z, Mem.valid_block m₀ z → Mem.valid_block mE z
  fresh : ∀ z ∈ I.a.caller, ¬ Mem.valid_block m₀ z ∧ Mem.valid_block mE z
  bD0 : ¬ Mem.valid_block m₀ I.a.bD
  bDn : I.a.bD ∉ I.a.caller
  work : I.D.Work mE
  noWork : ∀ z, ¬ I.D.IsWork mE z
  tables : I.D.Tables mE
  dyn : DynAt mE I.D.wsP I.D.wsS 8 I.a.capD I.a.bD
  capD : 2 * 500 * I.a.M ≤ I.a.capD
  zeros : Alloc.Zeros mE I.a.bD (8 * I.a.capD)
  opts : OptionsAtG mE I.a.bopt I.a.bout I.a.bua I.a.bdg
  graph : I.D.GraphRep mE I.a.gl I.a.bg Ptrofs.zero I.a.G I.a.M
  graphOk : O.GraphOk I.a.G
  lab : ArrayAt mE .Mint32 I.a.bl 0 (ints I.a.lab0) n
  ptn : ArrayAt mE .Mint32 I.a.bp 0 (ints (Harness.harnessPtn n I.a.ends)) n
  orbits : ∃ v, ArrayAt mE .Mint32 I.a.bo 0 v n
  cpre : I.D.CanonPre mE I.a.bc Ptrofs.zero I.a.M n
  bcPerm : Mem.perm mE I.a.bc (zOfInt 0) .Cur .Nonempty
  stR : Mem.range_perm mE I.a.bst (zOfInt 0) (zOfInt 88) .Cur .Freeable
  pw : I.a.caller.Pairwise (· ≠ ·)
  n0 : 0 < n
  nmax : n ≤ 65536
  M0 : 0 < I.a.M
  nM : n ≤ 64 * I.a.M
  Ml : I.a.M ≤ 1024
  bIfresh : ¬ Mem.valid_block mE bI
  bIfree : Mem.valid_access m1 .Mint32 bI (zOfInt 0) .Freeable
  u1 : Unch mE m1 (fun z => ¬ Mem.valid_block mE z)
  g1 : ∀ z, Mem.valid_block mE z → Mem.valid_block m1 z

/-- The blocks `nauty()` handles besides the globals: the caller's (graph block
first), the workspace, `initstatus`, and the nine allocations. -/
abbrev topNew (I : TopIn ge O n) (bI : block) (cb : Nat → Nat × block) : List block :=
  [I.a.bg, I.a.bl, I.a.bp, I.a.bo, I.a.bst, I.a.bc, I.a.bD, bI, (cb 0).2, (cb 1).2, (cb 2).2,
    (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2]

/-- The nine allocations of `tAlloc` (`cb i`: capacity and block of
`allocDsG`'s entry `i`), with `topNew` pairwise distinct and new in `m₀`. -/
structure TopBlocks (I : TopIn ge O n) (m₀ m1 : mem) (bI : block) (cb : Nat → Nat × block) :
    Prop where
  pw : (topNew I bI cb).Pairwise (· ≠ ·)
  fresh : ∀ x ∈ topNew I bI cb, ¬ Mem.valid_block m₀ x
  cbFresh : ∀ i < 9, ¬ Mem.valid_block m1 (cb i).2
  caps : ∀ i (h : i < (allocDsG I.a.M n).length), (allocDsG I.a.M n)[i].n ≤ (cb i).1

/-- The temporaries of the parameters are those on entry. -/
def TempsOk (I : TopIn ge O n) (le : temp_env) : Prop :=
  ∀ x ∈ [dense.id.g_arg, dense.id.lab, dense.id.ptn, dense.id.active_arg,
    dense.id.orbits_arg, dense.id.options, dense.id.stats_arg, dense.id.ws_arg, dense.id.worksize,
    dense.id.m_arg, dense.id.n_arg, dense.id.canong_arg], PTree.get x le = PTree.get x I.a.temps

/-- The globals `SegA` writes, besides the nine allocations' blocks. -/
abbrev writesA (I : TopIn ge O n) : List block :=
  [E.dispatch, E.m, E.n, E.nautyDefltworkSz, E.nautyDefltwork, E.nautyFixedptsSz,
    E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz, E.nautyWorkperm,
    E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab, E.nautyFirstcodeSz,
    E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz, E.nautyFirsttc,
    E.allocM, E.tcnode0] ++ optTargetsG.map Prod.snd ++ [I.a.bp]

/-- Before `tInit`: after the dispatch copy, the checks, the nine allocations,
the target-cell reset, the option copies and the partition. Facts at `m`. -/
structure BndB (I : TopIn ge O n) (m₀ mE m1 : mem) (bI : block) (cb : Nat → Nat × block)
    (le : temp_env) (m : mem) : Prop where
  ctx : TopCtx I m₀ mE m1 bI
  blocks : TopBlocks I m₀ m1 bI cb
  temps : TempsOk I le
  numcells : PTree.get dense.id.numcells le = some (.Vint (ir I.a.ends.length))
  frame : Unch m1 m (fun z => ¬ Mem.valid_block m1 z ∨ z ∈ writesA I)
  grow : ∀ z, Mem.valid_block m1 z → Mem.valid_block m z
  cbValid : ∀ i < 9, Mem.valid_block m (cb i).2
  disp : DispatchAtG I.D.toDispatchRep m I.a.M
  mm : IntAt m E.m I.a.M
  nn : IntAt m E.n n
  opts : Facts m (optFactsG I.a.bout I.a.bua I.a.bo I.a.bst)
  options : OptionsAtG m I.a.bopt I.a.bout I.a.bua I.a.bdg
  dyn : ∀ i (h : i < (allocDsG I.a.M n).length), DynAt m (allocDsG I.a.M n)[i].bp
    (allocDsG I.a.M n)[i].bs (allocDsG I.a.M n)[i].c (cb i).1 (cb i).2
  /-- Every allocated block but `active`'s is still zero-filled. -/
  zeros : ∀ i (h : i < (allocDsG I.a.M n).length), i ≠ 2 →
    Alloc.Zeros m (cb i).2 ((allocDsG I.a.M n)[i].c * (cb i).1)
  ptn : ArrayAt m .Mint32 I.a.bp 0 (ints (initPtn n Search.nautyInf I.a.ends)) n
  active : ∃ aw : Nat → Lib.Integers.int64, ArrayAt m .Mint64 (cb 2).2 0 (Set.longs aw) I.a.M ∧
    SetRep (fun w => bv64 (aw w)) I.a.M (initActive n I.a.ends)
  allocM : IntAt m E.allocM I.a.M
  tcnode0 : FieldAt m .Mint64 E.tcnode0 0 Vnullptr
  work : I.D.Work m
  noWork : ∀ z, ¬ I.D.IsWork m z
  tables : I.D.Tables m
  etables : Dispatch.ETables m
  graph : I.D.GraphRep m I.a.gl I.a.bg Ptrofs.zero I.a.G I.a.M
  cpre : I.D.CanonPre m I.a.bc Ptrofs.zero I.a.M n

/-- The globals and blocks `SegB` writes besides `D`'s written globals:
`g`, `canong`, `initstatus`, `canong`'s block (`init`), the orbits, the
statistics, `fixedpts`'s block, the level counters and the workspace globals. -/
abbrev writesB (I : TopIn ge O n) (bI : block) (cb : Nat → Nat × block) : List block :=
  [E.g, E.canong, bI, I.a.bc, I.a.bo, I.a.bst, (cb 1).2, E.noncheaplevel, E.eqlevCanon,
    E.workspace, E.worktop, E.fmptr, E.needshortprune, E.invarsuclevel, E.invsuccesses,
    E.invapplics] ++ I.D.wglobs

/-- Before `tRoot`: after `init`, the orbits, the statistics and the workspace.
`prev` is `BndB` at `m7`; the new facts are at `m`, with `init`'s store
location `cl`. -/
structure BndC (I : TopIn ge O n) (m₀ mE m1 : mem) (bI : block) (cb : Nat → Nat × block)
    (le7 : temp_env) (m7 : mem) (cl : I.D.CLoc) (le : temp_env) (m : mem) : Prop where
  prev : BndB I m₀ mE m1 bI cb le7 m7
  frame : Unch m7 m (fun z => ¬ Mem.valid_block m7 z ∨ z ∈ writesB I bI cb)
  grow : ∀ z, Mem.valid_block m7 z → Mem.valid_block m z
  temps : TempsOk I le
  numcells : PTree.get dense.id.numcells le = some (.Vint (ir I.a.ends.length))
  g : PtrAt m E.g (.Vptr I.a.bg Ptrofs.zero)
  canong : PtrAt m E.canong (.Vptr I.a.bc Ptrofs.zero)
  initstatus : IntAt m bI 0
  bIfree : Mem.valid_access m .Mint32 bI (zOfInt 0) .Freeable
  canon : I.D.CanonRep m cl I.a.bc Ptrofs.zero I.a.M (O.blank I.a.G) 0
  canonNew : I.D.init ≠ Vnullptr → ∀ z ∈ I.D.canonBlocks cl I.a.bc,
    z = I.a.bc ∨ ¬ Mem.valid_block m7 z
  /-- With an `init` procedure, the store's blocks are distinct and none of
  them is a scratch block in use (`initSpec`'s postcondition, carried along). -/
  canonPw : I.D.init ≠ Vnullptr → (I.D.canonBlocks cl I.a.bc).Pairwise (· ≠ ·) ∧
    ∀ z ∈ I.D.canonBlocks cl I.a.bc, ¬ I.D.IsWork m z
  work : I.D.Work m
  workNew : ∀ z, I.D.IsWork m z → ¬ Mem.valid_block m7 z
  tables : I.D.Tables m
  orbits : ArrayAt m .Mint32 I.a.bo 0 (ints (Array.ofFn (n := n) fun i => i.val)) n
  grpsize1 : FieldAt m .Mfloat64 I.a.bst 0
    (.Vfloat (CompCert4Lean.Lib.Floats.Float.of_bits (lr 4607182418800017408)))
  grpsize2 : FieldAt m .Mint32 I.a.bst 8 (.Vint (ir 0))
  numorbits : FieldAt m .Mint32 I.a.bst 12 (.Vint (ir n))
  numgenerators : FieldAt m .Mint32 I.a.bst 16 (.Vint (ir 0))
  errstatus : FieldAt m .Mint32 I.a.bst 20 (.Vint (ir 0))
  numnodes : FieldAt m .Mint64 I.a.bst 24 (.Vlong (lr 0))
  numbadleaves : FieldAt m .Mint64 I.a.bst 32 (.Vlong (lr 0))
  maxlevelW : Mem.valid_access m .Mint32 I.a.bst (zOfInt 40) .Writable
  tctotal : FieldAt m .Mint64 I.a.bst 48 (.Vlong (lr 0))
  canupdates : FieldAt m .Mint64 I.a.bst 56 (.Vlong (lr 0))
  stPerm : Mem.range_perm m I.a.bst (zOfInt 0) (zOfInt 88) .Cur .Freeable
  fixedpts : ArrayAt m .Mint64 (cb 1).2 0 (Set.longs fun _ => lr 0) I.a.M
  dynF : DynAt m E.nautyFixedpts E.nautyFixedptsSz 8 (cb 1).1 (cb 1).2
  noncheaplevel : IntAt m E.noncheaplevel 1
  eqlevCanon : IntAt m E.eqlevCanon (-1)
  workspace : PtrAt m E.workspace (.Vptr I.a.bD Ptrofs.zero)
  worktop : PtrAt m E.worktop (.Vptr I.a.bD (Ptrofs.repr (zOfInt (0 + 8 * (2 * 500 * I.a.M)))))
  fmptr : PtrAt m E.fmptr (.Vptr I.a.bD (Ptrofs.repr (zOfInt (0 + 8 * (2 * I.a.M * 0)))))
  needshortprune : IntAt m E.needshortprune 0
  invarsuclevel : IntAt m E.invarsuclevel 2000000002
  invsuccesses : FieldAt m .Mint64 E.invsuccesses 0 (.Vlong (lr 0))
  invapplics : FieldAt m .Mint64 E.invapplics 0 (.Vlong (lr 0))

/-- The search's locations: the caller's arrays, the workspace and the nine
allocations. -/
def topS (I : TopIn ge O n) (cb : Nat → Nat × block) : SLoc :=
  { bg := I.a.bg, gofs := Ptrofs.zero, gw := fun _ => lr 0, bl := I.a.bl, lofs := Ptrofs.zero,
    bp := I.a.bp, pofs := Ptrofs.zero, bo := I.a.bo, oofs := Ptrofs.zero, bst := I.a.bst,
    sofs := Ptrofs.zero, bc := I.a.bc, cofs := Ptrofs.zero, bws := I.a.bD, wofs := Ptrofs.zero,
    bA := (cb 2).2, capA := (cb 2).1, bF := (cb 1).2, capF := (cb 1).1, bWP := (cb 3).2,
    capWP := (cb 3).1, bFL := (cb 4).2, capFL := (cb 4).1, bCL := (cb 5).2, capCL := (cb 5).1,
    bFC := (cb 6).2, capFC := (cb 6).1, bCC := (cb 7).2, capCC := (cb 7).1, bTC := (cb 8).2,
    capTC := (cb 8).1, bUA := I.a.bua, M := I.a.M, capD := I.a.capD }

/-- After the root call: `prev` is `BndC` at the call's memory `mR` (temporaries
`leR`), the root state there is `SearchAtG … I.root true false`, and the
result at `m` is `wp_tRootG`'s, with the root's emitted words those of `gens`. -/
structure BndD (I : TopIn ge O n) (m₀ mE m1 : mem) (bI : block) (cb : Nat → Nat × block)
    (le7 : temp_env) (m7 : mem) (cl : I.D.CLoc) (leR : temp_env) (mR : mem) (t : trace)
    (le : temp_env) (m : mem) : Prop where
  prev : BndC I m₀ mE m1 bI cb le7 m7 cl leR mR
  root : SearchAtG I.D.toDispatchRep mR (topS I cb) I.a.gl cl I.a.G I.root true false
  search : SearchAtG I.D.toDispatchRep m (topS I cb) I.a.gl cl I.a.G I.run.2 false
    (exitValue 1 I.run.1).2
  emits : Emits t (gensWords I.a.gens n)
  chain : ∃ chain, TcChain m I.a.M E.tcnode0 chain ∧
    TcOkG I.D.toDispatchRep m (topS I cb) I.a.gl cl chain ∧ 1 ≤ chain.length ∧
    ∀ p ∈ chain, ¬ Mem.valid_block mR p.1 ∧ ¬ Mem.valid_block mR p.2
  frame : NodeFrameG I.D.toDispatchRep mR m (topS I cb) I.a.gl cl [] 1
  workMono : ∀ z, IsWorkG I.D.toDispatchRep m z →
    IsWorkG I.D.toDispatchRep mR z ∨ ¬ Mem.valid_block mR z
  unwind : ∀ tg sh, I.run.1 = .unwind tg sh → tg < 1
  retval : PTree.get dense.id.«retval» le = some (.Vint (ir (exitValue 1 I.run.1).1))
  temps : ∀ x, x ≠ dense.id.«retval» → x ≠ idOf 735 → PTree.get x le = PTree.get x leR

/-- After `updatecan` and the copy of `canonlab` into `lab`: `prev` is `BndD` at
`mP` (temporaries `leP`), the result at `m` is `wp_tPostG`'s. -/
structure BndE (I : TopIn ge O n) (m₀ mE m1 : mem) (bI : block) (cb : Nat → Nat × block)
    (le7 : temp_env) (m7 : mem) (cl : I.D.CLoc) (leR : temp_env) (mR : mem) (t : trace)
    (leP : temp_env) (mP : mem) (le : temp_env) (m : mem) : Prop where
  prev : BndD I m₀ mE m1 bI cb le7 m7 cl leR mR t leP mP
  search : SearchAtG I.D.toDispatchRep m (topS I cb) I.a.gl cl I.a.G
    (postStateG I.C I.a.G I.run.2) false (exitValue 1 I.run.1).2
  canon : I.D.CanonRep m cl I.a.bc Ptrofs.zero I.a.M
    (O.updatecan I.a.G (O.rows I.run.2.canong) I.run.2.canonlab I.run.2.samerows) n
  step : SStepG I.D.toDispatchRep mP m (topS I cb) I.a.gl cl
  temps : ∀ x, x ≠ dense.id.«i» → x ≠ idOf 736 → PTree.get x le = PTree.get x leP

variable {xi : ExternalCalls}

/-- What `satisfies_internal` asks of the body for `nautySpecG` at the call
memory `mE`: the function's postcondition after the release of its locals. -/
def topPost (I : TopIn ge O n) (mE : mem) : Post :=
  { normal := fun t e _ m => ∃ m', Mem.free_list m (blocks_of_env ge e) = some m' ∧
      I.spec.post I.a.args mE t .Vundef m',
    ret := fun t v m' => I.spec.post I.a.args mE t v m' }

variable (xi) in
/-- Segment A: entry to `tInit`. -/
def SegA (I : TopIn ge O n) : Prop :=
  TopHyps xi I → ∀ (Q : Post) (m₀ mE m1 : mem) (bI : block), TopCtx I m₀ mE m1 bI →
    (∀ cb le m, BndB I m₀ mE m1 bI cb le m →
      Wp xi ge dense.fn.nauty Nauty.tInit Q (nEnv bI) le m) →
    Wp xi ge dense.fn.nauty Nauty.body Q (nEnv bI) I.a.temps m1

variable (xi) in
/-- Segment B: `tInit` to `tRoot`. -/
def SegB (I : TopIn ge O n) : Prop :=
  TopHyps xi I → ∀ (Q : Post) (m₀ mE m1 : mem) (bI : block) (cb : Nat → Nat × block)
    (le7 : temp_env) (m7 : mem), BndB I m₀ mE m1 bI cb le7 m7 →
    (∀ cl le m, BndC I m₀ mE m1 bI cb le7 m7 cl le m →
      Wp xi ge dense.fn.nauty Nauty.tRoot Q (nEnv bI) le m) →
    Wp xi ge dense.fn.nauty Nauty.tInit Q (nEnv bI) le7 m7

variable (xi) in
/-- Segment C: the root state and the root call. -/
def SegC (I : TopIn ge O n) : Prop :=
  TopHyps xi I → ∀ (Q : Post) (m₀ mE m1 : mem) (bI : block) (cb : Nat → Nat × block)
    (le7 : temp_env) (m7 : mem) (cl : I.D.CLoc) (leR : temp_env) (mR : mem),
    BndC I m₀ mE m1 bI cb le7 m7 cl leR mR →
    (∀ t le m, BndD I m₀ mE m1 bI cb le7 m7 cl leR mR t le m →
      Wp xi ge dense.fn.nauty Nauty.tPost (Q.after t) (nEnv bI) le m) →
    Wp xi ge dense.fn.nauty Nauty.tRoot Q (nEnv bI) leR mR

variable (xi) in
/-- Segment D: `tPost` up to `tFree`. -/
def SegD (I : TopIn ge O n) : Prop :=
  TopHyps xi I → ∀ (Q : Post) (m₀ mE m1 : mem) (bI : block) (cb : Nat → Nat × block)
    (le7 : temp_env) (m7 : mem) (cl : I.D.CLoc) (leR : temp_env) (mR : mem) (t : trace)
    (leP : temp_env) (mP : mem), BndD I m₀ mE m1 bI cb le7 m7 cl leR mR t leP mP →
    (∀ le m, BndE I m₀ mE m1 bI cb le7 m7 cl leR mR t leP mP le m →
      Wp xi ge dense.fn.nauty Nauty.tFree Q (nEnv bI) le m) →
    Wp xi ge dense.fn.nauty Nauty.tPost Q (nEnv bI) leP mP

variable (xi) in
/-- Segment E: `tFree` and `nautySpecG`'s postcondition. -/
def SegE (I : TopIn ge O n) : Prop :=
  TopHyps xi I → ∀ (m₀ mE m1 : mem) (bI : block) (cb : Nat → Nat × block)
    (le7 : temp_env) (m7 : mem) (cl : I.D.CLoc) (leR : temp_env) (mR : mem) (t : trace)
    (leP : temp_env) (mP : mem) (le : temp_env) (m : mem),
    BndE I m₀ mE m1 bI cb le7 m7 cl leR mR t leP mP le m →
    Wp xi ge dense.fn.nauty Nauty.tFree ((topPost I mE).after t) (nEnv bI) le m

/-- `nauty()` meets `nautySpecG` on `I` given the five segments. -/
theorem nauty_satisfiesI (I : TopIn ge O n) (h : TopHyps xi I) (hA : SegA xi I) (hB : SegB xi I)
    (hC : SegC xi I) (hD : SegD xi I) (hE : SegE xi I) :
    Satisfies xi ge (.Internal dense.fn.nauty) I.spec := by
  refine satisfies_internal (Entry := fun _ m e le m₁ => ∃ bI, e = nEnv bI ∧ le = I.a.temps ∧
    ¬ Mem.valid_block m bI ∧ Mem.valid_access m₁ .Mint32 bI (zOfInt 0) .Freeable ∧
    Unch m m₁ (fun z => ¬ Mem.valid_block m z) ∧ (∀ z, Mem.valid_block m z → Mem.valid_block m₁ z))
    ?_ ?_
  · rintro args m ⟨rfl, -⟩
    exact nauty_entryG I.a.bg I.a.bl I.a.bp I.a.bo I.a.bopt I.a.bst I.a.bD I.a.bc
      (2 * 500 * I.a.M) I.a.M n m
  rintro args mE ⟨rfl, ⟨m₀, hI, hu0, hgrow0, hfresh, hbD0, hbDn⟩, hWk, hnW, hTab, hDW, hcapD, hZD,
    hopt, hgr, hgok, hlab, hptn, hob, hcpre, hbcp, hstR, hpw, hn0, hnmax, hM0, hnM, hMl⟩
  rw [triple_iff_wp]
  rintro e le m1 ⟨bI, rfl, rfl, hbI, hfI, hu1, hg1⟩
  rw [dense.fn.nauty.fn_body_eq, Nauty.body_eq]
  refine hA h (topPost I mE) m₀ mE m1 bI
    ⟨hI, hu0, hgrow0, hfresh, hbD0, hbDn, hWk, hnW, hTab, hDW, hcapD, hZD, hopt, hgr, hgok, hlab,
      hptn, hob, hcpre, hbcp, hstR, hpw, hn0, hnmax, hM0, hnM, hMl, hbI, hfI, hu1, hg1⟩ ?_
  intro cb le7 m7 hb
  refine hB h _ m₀ mE m1 bI cb le7 m7 hb ?_
  intro cl leR mR hc
  refine hC h _ m₀ mE m1 bI cb le7 m7 cl leR mR hc ?_
  intro t leP mP hd
  refine hD h _ m₀ mE m1 bI cb le7 m7 cl leR mR t leP mP hd ?_
  intro le m he
  exact hE h m₀ mE m1 bI cb le7 m7 cl leR mR t leP mP le m he

/-- `nauty()` meets `nautySpecG` given the five segments, with
`nauty_satisfiesG`'s hypotheses. -/
theorem nauty_satisfiesG_of (D : DispatchC ge O) (C : Classifier O) (L : PolicyLink O n)
    {G : O.Gr n} (Lw : NodeLaws L G) (Em : Bool → Nat → Nat → SearchState n (O.Canon n) → List Int)
    (hOff : EmLawOffG Em G) (hFirst : EmLawFirstG Em G) (hL : TopLawsG D.toDispatchRep)
    (gl : D.GLoc) (lab0 : Array Nat) (ends : List Nat) (c0 : O.Canon n) (gens : List (Array Nat))
    (hsort : ends.Pairwise (· < ·)) (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends)
    (hlen : ends.length ≤ n) (hblank : O.rows c0 = O.blank G)
    (hinv : SInvG O G (rootG lab0 ends c0))
    (hok : Lw.NodeOk true 1 ends.length (rootG lab0 ends c0))
    (hEm : Em true 1 ends.length (rootG lab0 ends c0) = gensWords gens n)
    (hcl : ∀ i < n, (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab[i]! < n)
    (hcs : ∀ u < n, ∃ i < n, (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab[i]! = u)
    (hfit : O.Fits G (O.rows (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canong)
      (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab
      (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.samerows)
    (M : Nat) (bopt bout bua bdg : block) (hAut : AutomCb xi bua)
    (bg bl bp bo bst bc : block) (capD : Nat) (bD : block)
    (hA : SegA xi (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst,
      bc, capD, bD⟩, C, L, Lw, Em⟩ : TopIn ge O n))
    (hB : SegB xi (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst,
      bc, capD, bD⟩, C, L, Lw, Em⟩ : TopIn ge O n))
    (hC : SegC xi (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst,
      bc, capD, bD⟩, C, L, Lw, Em⟩ : TopIn ge O n))
    (hD : SegD xi (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst,
      bc, capD, bD⟩, C, L, Lw, Em⟩ : TopIn ge O n))
    (hE : SegE xi (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst,
      bc, capD, bD⟩, C, L, Lw, Em⟩ : TopIn ge O n)) :
    Satisfies xi ge (.Internal dense.fn.nauty)
      (nautySpecG D.toDispatchRep G gl lab0 ends c0 gens M bopt bout bua bdg bg bl bp bo bst bc
        capD bD) :=
  nauty_satisfiesI _ ⟨hOff, hFirst, hL, hsort, hlt, hlast, hlen, hblank, hinv, hok, hEm, hcl, hcs,
    hfit, hAut⟩ hA hB hC hD hE

end Generic

end NautyVerified.Proofs.Top
