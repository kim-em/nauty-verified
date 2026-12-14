import Track4.Sp.Fn.Search.Spec
import Track4.Sp.Lib.RomInv

/-!
# The contract of `nauty()` in the sparse image

`nauty(g, lab, ptn, active = NULL, orbits, options, stats, ws, worksize = 2 * 500 * M, M, n,
canong)` (chunk 25, `0x403df0`) as `densenauty` calls it, mirroring the Clight `nautySpecG`
(`NautyVerified/Proofs/Top/NautySpecG.lean`) for the sparse dispatch:

* the options block (`optionblk`, 128 bytes at `optA = 0x414000`, `OptsAt`) holds the values
  `main` leaves in it (Clight `OptionsAtG`): `getcanon = 1`, `defaultptn = 0`, `digraph = 0`,
  `userautomproc = emit_generator`, `outfile = outf`, `tc_level = 100`, `maxinvarlevel = 1`,
  `dispatch = &dispatch_graph`, `schreier = 0`, the rest `0`/`NULL` (the two padding words free);
* `dispatch_sparse` (`DispAt`, 11 pointers at `dispA = 0x4140a0`) holds the sparse dispatch
  vector (Clight `TopInitG.dvec`);
* nauty.c's statics are all zero (fresh `.bss`), nautil.c's are any `NautilAt`, naugraph.c's
  hold the workspace pair `(capD, ws)` that `densenauty` allocated, and the workspace's
  `8 * capD` bytes are zero (Clight `DynAt … capD bD ∧ Zeros bD`) (`NautyIn`);
* `lab`/`ptn` hold HexGraphIso's initial partition of `G` in the harness's encoding
  (`harnessPtn`), `orbits` and `canong` are owned with any contents, `stats` is 88 owned bytes;
* the output stream is `O`, and the allocator's `Heap`.

Afterwards (Clight `nautySpecG.post`), with `r` the root node's run
`hexNode true (ctxOf G) 1 (rootCells G) (rootSt G)`: `lab` holds `r.2.canonlab`, `orbits`
`r.2.orbits`, `canong` the canonical graph `updatecan ⟨rowsOf G⟩ r.2.canong r.2.canonlab
r.2.samerows` (all `n` rows), the `statsblk` the eight statistics of `r.2` (`StatsAt … false`:
`numorbits`, `numgenerators`, `errstatus = 0`, `numnodes`, `numbadleaves`, `maxlevel`,
`tctotal`, `canupdates`), the output gained the generators the search emitted, the options block,
dispatch vector, graph and stack arguments are unchanged; everything `nauty()` allocated or
reset, `ptn`, the statics and the workspace are `Junk`. The read-only tables stay readable
(`Tabs`).

The stack: `nauty()`'s frame is 136 bytes and it enters `firstpathnode0` 144 bytes below its own
return address, so it needs `nautyStack n = 144 + nodeStack n 1 dispatchDepth`.
-/

namespace Track4.Sp.NautyTop

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Hex.GraphIso.Nauty (VSet)
open Track4.SparseDispatch (SgLoc SgAt CanonSgAt SgInitAt NausparseAt)
open Track4.Sparse Track4.Sp.NautyState Track4.Sp.IO Track4.Fn Track4.Sp.Fn Track4.Sp.Search Track4.Sp.Dispatch

/-! ## The options block -/

/-- The members of an `optionblk` (128 bytes, x86-64 layout). -/
inductive OptF where
  | getcanon | digraph | writeautoms | writemarkers | defaultptn | cartesian | linelength
  | pad0 | outfile | userrefproc | userautomproc | userlevelproc | usernodeproc
  | usercanonproc | invarproc | tcLevel | mininvarlevel | maxinvarlevel | invararg
  | dispatch | schreier | pad1 | extraOptions
  deriving DecidableEq, Repr

namespace OptF

/-- The member's offset. -/
def off : OptF → Nat
  | .getcanon => 0 | .digraph => 4 | .writeautoms => 8 | .writemarkers => 12
  | .defaultptn => 16 | .cartesian => 20 | .linelength => 24 | .pad0 => 28
  | .outfile => 32 | .userrefproc => 40 | .userautomproc => 48 | .userlevelproc => 56
  | .usernodeproc => 64 | .usercanonproc => 72 | .invarproc => 80 | .tcLevel => 88
  | .mininvarlevel => 92 | .maxinvarlevel => 96 | .invararg => 100 | .dispatch => 104
  | .schreier => 112 | .pad1 => 116 | .extraOptions => 120

/-- The member's width in bytes. -/
def width : OptF → Nat
  | .outfile | .userrefproc | .userautomproc | .userlevelproc | .usernodeproc
  | .usercanonproc | .invarproc | .dispatch | .extraOptions => 8
  | _ => 4

/-- The members in address order. -/
def all : List OptF :=
  [.getcanon, .digraph, .writeautoms, .writemarkers, .defaultptn, .cartesian, .linelength,
    .pad0, .outfile, .userrefproc, .userautomproc, .userlevelproc, .usernodeproc,
    .usercanonproc, .invarproc, .tcLevel, .mininvarlevel, .maxinvarlevel, .invararg,
    .dispatch, .schreier, .pad1, .extraOptions]

theorem mem_all (f : OptF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end OptF

/-- The options block's address (`main`'s static `options`, `.data`). -/
abbrev optA : BitVec 64 := 0x414000#64

/-- `dispatch_graph`'s address (`.data`). -/
abbrev dispA : BitVec 64 := 0x4140a0#64

/-- The options block. -/
def optR : Region OptF where
  all := OptF.all
  width := OptF.width
  addr f := optA + BitVec.ofNat 64 f.off
  nodup := OptF.nodup_all
  complete := OptF.mem_all

theorem optR_size : optR.size = 128 := by decide

theorem optR_tiles : optR.tiles optR.all optA = true := by decide

/-- The options as `main` leaves them (Clight `OptionsAtG`), `outfile = outf`; the padding
words are `fr`'s. -/
def optVals (outf : Int) (fr : OptF → Int) : OptF → Int
  | .getcanon => 1
  | .linelength => 78
  | .outfile => outf
  | .userautomproc => emitGeneratorA
  | .tcLevel => 100
  | .maxinvarlevel => 1
  | .dispatch => ptr dispA
  | .pad0 => fr .pad0
  | .pad1 => fr .pad1
  | _ => 0

/-- The options block holds the harness's options. -/
def OptsAt (outf : Int) : Mem 64 → Prop := fun m => ∃ fr, optR.At (optVals outf fr) m

/-! ## The dispatch vector -/

/-- `dispatch_graph`'s slots: `isautom`, `testcanlab`, `updatecan`, `refine`, `refine1`,
`cheapautom`, `targetcell`, `freedyn = nausparse_freedyn`, `check = nausparse_check`,
`init = init_sg`, `cleanup = NULL` (all `_sg`; both refinement slots `refine_sg`). -/
def dispVals : Nat → Int := fun i =>
  [isautomA, testcanlabA, updatecanA, refineA, refine1A, cheapautomA, targetcellA,
    nausparseFreedynA, nausparseCheckA, initA, 0].getD i 0

/-- `dispatch_graph` holds the sparse dispatch vector. -/
def DispAt : Mem 64 → Prop := CellsAt 8 dispA dispVals 11

/-! ## The arguments, the statics and the root -/

/-- A pointer argument passed on the stack. -/
def ArgPtr (a p : BitVec 64) : Mem 64 → Prop := cell 8 a (ptr p)

/-- `nauty()`'s six stack arguments above the return address at `sp`: `stats`, `ws`,
`worksize = 2 * 500 * M`, `M`, `n`, `canong`. -/
def NautyArgs (sp sb ws pc : BitVec 64) (M n : Nat) : Mem 64 → Prop :=
  ArgPtr (sp + 8) sb ⋆ (ArgPtr (sp + 16) ws ⋆ (ArgInt (sp + 24) (2 * wsPairs * M) ⋆
    (ArgInt (sp + 32) M ⋆ (ArgInt (sp + 40) n ⋆ ArgPtr (sp + 48) pc))))

/-- The statics at `nauty()`'s entry: nauty.c's all zero (fresh `.bss`), nautil.c's, and
naugraph.c's with `densenauty`'s workspace pair `(capD, ws)`. -/
def NautyIn (capD : Nat) (ws : BitVec 64) : Mem 64 → Prop :=
  nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ NausparseAt capD (ptr ws))

/-- The harness's `ptn` for cell ends `ends` (verbatim copy of Clight `Harness.harnessPtn`):
`0` at a cell end, `1` elsewhere. -/
def harnessPtn (n : Nat) (ends : List Nat) : Array Nat :=
  Array.ofFn (n := n) fun i => if i.val ∈ ends then 0 else 1

/-- HexGraphIso's sparse initial partition of `G` (the harness's `lab` and cell ends). -/
abbrev rootPart {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) : Array Nat × List Nat :=
  Hex.GraphIso.Nauty.Sparse.initialPartitionWith n k G.coloring.cells.toArray Fin.val

/-- The search state `nauty()` starts the root node from (Clight `sparseInitialC`; its store is
the blank one, no row meaningful while `samerows = 0`). -/
abbrev rootSt {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) : Search n :=
  NautyVerified.Spec.SearchInf.sparseInitialC (.ofGraph G.graph) (rootPart G).1 (rootPart G).2

/-- The root's number of cells. -/
abbrev rootCells {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) : Nat :=
  (rootPart G).2.length

/-- The stack `nauty()` needs below its return address: its 136-byte frame and the root node's
return address, then the root node's need. -/
abbrev nautyStack (n : Nat) : Nat := 144 + nodeStack n 1 dispatchDepth

/-- `nauty()`'s entry in the sparse image (chunk 25, `0x403df0`). -/
noncomputable def sparseNauty : Int64 := sparseProg.toExecutable.addrOf 3019

/-- The `.rodata` constants `nauty()` loads beyond `Tabs`: the four 16-byte SSE constants at
`0x411030`..`0x41106f` (the `orbits[i] = i` initialisation and the stats store at `0x403f29`). -/
abbrev nautyRoA : BitVec 64 := 0x411030#64

/-- The 8-byte constant `1.0` (`grpsize1`) at `0x411828`. -/
abbrev nautyOneA : BitVec 64 := 0x411828#64

/-- The harness's `stdout` global (0x414128). `nauty()` reads it at 0x40444d through a `cmove`,
whose source Kraken always loads, so the contract owns it even though `outfile` is set. -/
abbrev stdoutA : BitVec 64 := 0x414128#64

/-! ## The contract -/

/-- **The contract of `nauty()`** as `sparsenauty` calls it on the coloured sparse graph `G`
(Clight `nautySpecG` with the sparse dispatch). Locations: the `sparsegraph` `sg` (arrays `L`),
`lab` `pl`, `ptn` `pp`, `orbits` `po`, the `statsblk` `sb`, the `canong` struct `pc` (80 zero
bytes, `SG_INIT`; `init_sg` allocates its arrays), the workspace `ws` (`capD` setwords); `M`
setwords per row; the options' `outfile` value `outf`; the output `O`, the frame `R`. -/
def nautyContract {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64)
    (L : SgLoc) (pl pp po sb pc ws : BitVec 64) (capD M : Nat) (outf : Int)
    (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage sparseNauty ra
    (fun os t =>
      SysV.Call (nautyStack n)
        (NautyArgs t.regs.rsp.toBitVec sb ws pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
          (NautyIn capD ws ⋆ (Zeros (8 * capD) ws ⋆
          (SgAt sg L G.graph ⋆
          (CellsAt 4 pl (arrInt (rootPart G).1) n ⋆
          (CellsAt 4 pp (arrInt (harnessPtn n (rootPart G).2)) n ⋆
          ((fun m => ∃ v, CellsAt 4 po v n m) ⋆
          (SgInitAt pc ⋆
          (Owned 88 sb ⋆ (OutState os.out O ⋆ (Heap ⋆ R)))))))))))))) ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
      t.regs.rcx.toBitVec = 0 ∧ t.regs.r8.toBitVec = po ∧ t.regs.r9.toBitVec = optA ∧
      Tabs t ∧ RomInv sparseImage.romMem nautyRoA 64 t ∧ RomInv sparseImage.romMem nautyOneA 8 t ∧
      0 < n ∧ n ≤ 64 * M ∧ M ≤ 1024 ∧ 2 * wsPairs * M ≤ capD ∧
      4 ≤ pl.toNat ∧ pl.toNat + 4 * n ≤ 2 ^ 47 ∧ pp.toNat + 4 * n ≤ 2 ^ 47 ∧
      po.toNat + 4 * n ≤ 2 ^ 47 ∧ pc ≠ 0 ∧ pc.toNat + 80 ≤ 2 ^ 47 ∧
      ws.toNat + 8 * capD ≤ 2 ^ 47)
    (fun os t os' s =>
      let r := hexNode true (ctxOf G) 1 (rootCells G) (rootSt G)
      os'.stdin = os.stdin ∧
      SysV.Ret (nautyStack n)
        (NautyArgs t.regs.rsp.toBitVec sb ws pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
          (SgAt sg L G.graph ⋆
          (CellsAt 4 pl (arrInt r.2.canonlab) n ⋆
          (CellsAt 4 po (arrInt r.2.orbits) n ⋆
          ((fun m => ∃ cl, CanonSgAt pc cl (Hex.GraphIso.Nauty.Sparse.updatecan
            (.ofGraph G.graph) r.2.canong.toRows r.2.canonlab r.2.samerows) n m) ⋆
          (StatsAt sb r.2 false ⋆
          (OutState os'.out (O ++ decimalLines (emWords (ctxOf G) true 1 (rootCells G) (rootSt G))) ⋆
          (Heap ⋆ (Junk ⋆ R))))))))))))
        ra t s ∧
      Tabs s)

end Track4.Sp.NautyTop
