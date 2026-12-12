import Track4.Lib.NautyState
import Track4.Lib.IO
import Track4.Contract
import NautyVerified.Spec.NodeOk

/-!
# Contract templates over nauty's state

The statements (no proofs) of two dense-image contracts in the representation of
`Track4/Lib/NautyState.lean`, mirroring the Clight `FunSpec`s, as templates for the function
agents:

* `targetcellSpec` (Clight: `Proofs/Targetcell/Satisfies.lean`'s `targetcellSpec`, with
  `bestcell` inlined by gcc): `targetcell(g, lab, ptn, level, tc_level, digraph, hint, m, n)`
  returns HexGraphIso's `targetcell ⟨rows⟩ lab ptn level tcLevel hint`; it may reallocate
  naugraph.c's work arrays (`NaugraphAt`), drawing on the heap.
* `firstpathnode0Spec` (Clight: `Proofs/Search/Node/Spec.lean`'s `nodeSpec` with
  `first = true`): `firstpathnode0(lab, ptn, level, numcells, tcnode_parent)` is HexGraphIso's
  `node true` at `level` (`hexNode`); the returned `int` and `needshortprune` encode the `Exit`
  (`exitValue`), the statics hold the resulting search state, the output gained the generators
  `Em` reports, and the target-cell list keeps its first `level - 1` nodes (with their cells'
  contents) and has at least `level` nodes.

Both are `ProcSpec`s with Kraken's SysV conventions (`SysV.Call d`/`SysV.Ret d`, `d` bytes of
stack reserved: the theorems proving them take the bound on `d` as a hypothesis). The frame
`R` is arbitrary. Two parameters stand for predicates other files will define:

* `Heap`: the allocator's state (`Track4/Lib/Heap.lean`); it is the same predicate before and
  after an allocation, the arena pointers being existential in it;
* `Junk`: memory nobody owns any more (blocks a `DYNALLOC` abandons: `free` is a no-op), here
  `fun _ => True`.

## The gcc binary's layout against the Clight development's assumptions

* `nauty_kill_request` is a plain 4-byte `.bss` cell (`0x430378`) that nothing stores to, read
  by ordinary loads: no volatile-read assumption (`VloadsZero`) is needed, only that the cell
  holds 0 (`bssOf`).
* `firstpathnode`, `othernode`, `processnode`, `firstterminal`, `recover` are inlined into
  `firstpathnode0`/`othernode0`, and `bestcell` into `targetcell`: there are no separate
  contracts for them.
* `nauty.c`'s `bit[]` (`0x40d740`), nautil.c's (`0x40d9a0`), naugraph.c's (`0x40dba0`),
  schreier.c's (`0x40dde0`) are in `.rodata`, which is Kraken's read-only memory (`t.rom`), not
  data memory: they take no part in separation; the contracts ask `t.rom = denseImage.romMem`.
  `leftbit` and `bytecount` (Clight `Tables`) do not exist: gcc uses `popcnt`/`lzcnt`/`bsr`.
* Function pointers are code addresses (`bssOf`: the dispatch table at `0x4302c0`, 11 slots,
  `userautomproc = emit_generator = 0x401fe0`), not blocks; Clight's `bUA` and the `SLoc`
  blocks of the globals disappear, and their pairwise distinctness becomes separation.
* `free` is `ret`: Clight's `Malloced`/`DynAt` freeability conditions disappear, but abandoned
  blocks remain allocated (`Junk`).
* Extra statics the Clight development did not track: `gens`, `gp`, `defltwork`/`defltwork_sz`,
  `invapplics`, `invsuccesses`, `invarsuclevel`, `outfile`, `linelength`, `cartesian`, the
  dispatch slots `check` and `init`, `labelorg`, and the padding words; they are in the
  regions, free (`NautyF.free`) where the search does not read them.
* `alloc_m` is in `nauty.c`'s region, and `tcnode0` (16 bytes at `0x4301b0`) too: the head
  of the target-cell list is the field `tc0next`, so `NautyStatics` takes the list.
* The `statsblk` is `main`'s stack local, at the layout the Clight development assumed
  (`grpsize1` 0, `grpsize2` 8, `numorbits` 12, …, `canupdates` 56, 88 bytes).
-/

namespace Track4.NautyState

open Std Std.ExtHashMap
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet Search)
open Track4.Dense Track4.IO

/-- Memory nobody owns any more. -/
def Junk : Mem 64 → Prop := fun _ => True

/-- An `int` argument passed on the stack: the 8-byte slot at `a`, whose low 32 bits are `x`. -/
def ArgInt (a : BitVec 64) (x : Int) : Mem 64 → Prop := fun m =>
  ∃ v : BitVec 64, v.setWidth 32 = BitVec.ofInt 32 x ∧ cell 8 a v.toInt m

/-! ## `targetcell` -/

/-- `targetcell`'s entry in the dense image (chunk 52, `0x4091b0`). -/
noncomputable def denseTargetcell : Int64 := denseProg.toExecutable.addrOf 8974

/-- `targetcell(g, lab, ptn, level, tc_level, digraph, hint, m, n)`: with the graph `rows` at
`g`, the partition nest `(labv, ptnv)` closed at `level` at `lab`/`ptn`, and a hint below `n`,
returns the position of HexGraphIso's target cell. It changes nothing but naugraph.c's work
arrays (and the heap, from which they may be reallocated); `dnwork`'s pair is unchanged. -/
def targetcellSpec (Heap : Mem 64 → Prop) {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (d : Nat) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage denseTargetcell ra
    (fun _ t =>
      SysV.Call d (ArgInt (t.regs.rsp.toBitVec + 8) hint ⋆ ArgInt (t.regs.rsp.toBitVec + 16) M ⋆
        ArgInt (t.regs.rsp.toBitVec + 24) n ⋆
        (GraphAt g M gw rows ⋆ PartAt lab ptn n level labv ptnv ⋆ NaugraphAt dnSz dn ⋆ Heap ⋆
          R)) ra t ∧
      t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = lab ∧ t.regs.rdx.toBitVec = ptn ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tcLevel ∧
      t.regs.r9.toBitVec.setWidth 32 = 0 ∧
      t.rom = denseImage.romMem ∧
      0 < n ∧ n < 1073741824 ∧ n ≤ 64 * M ∧ 0 < M ∧ M < 33554432 ∧ level < 2147483648 ∧
      hint < n ∧ -2147483648 ≤ hint ∧ tcLevel < 2147483648)
    (fun os t os' s => os' = os ∧
      SysV.Ret d (ArgInt (t.regs.rsp.toBitVec + 8) hint ⋆ ArgInt (t.regs.rsp.toBitVec + 16) M ⋆
        ArgInt (t.regs.rsp.toBitVec + 24) n ⋆
        (GraphAt g M gw rows ⋆ PartAt lab ptn n level labv ptnv ⋆ NaugraphAt dnSz dn ⋆ Heap ⋆
          Junk ⋆ R)) ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint))

/-! ## `firstpathnode0` -/

/-- How nauty.c's nodes return an `Exit` (Clight `exitValue`): the returned level and the
`needshortprune` flag. -/
def exitValue (level : Nat) : Hex.GraphIso.Nauty.Exit → Int × Bool
  | .done => (level, false)
  | .unwind target short => (target, short)
  | .fuel => (level, false)

/-- The node fuel HexGraphIso uses at `level`. -/
abbrev nodeFuel (n level : Nat) : Nat := n + 3 - level

/-- HexGraphIso's node at `level`, as nauty.c runs it (`inf = NAUTY_INFINITY`,
`tc_level = 100`). -/
abbrev hexNode {n : Nat} (first : Bool) (ctx : Hex.GraphIso.Nauty.Ctx n) (level numcells : Nat)
    (st : Search n) : Hex.GraphIso.Nauty.Exit × Search n :=
  Hex.GraphIso.Nauty.node first ctx nautyInf 100 (nodeFuel n level) level numcells st

/-- The active set `refine` takes (Clight `Dispatch.ActiveOk`). -/
def ActiveOk {n : Nat} (ptn : Array Nat) (level numcells : Nat) (active : VSet n) : Prop :=
  (∀ v, active.mem v = true → v = 0 ∨ ptn[v - 1]! ≤ level) ∧ active.card ≤ numcells

/-- The dense node precondition (Clight `denseNodeOk`). -/
def denseNodeOk {n k : Nat} (G : Hex.GraphIso.Colored n k) (first : Bool) (level numcells : Nat)
    (st : Search n) : Prop :=
  NautyVerified.Spec.SearchInf.NodeOk G first level numcells st ∧
    ActiveOk st.ptn level numcells st.active

/-- `firstpathnode0`'s entry in the dense image (chunk 20, `0x402fb0`). -/
noncomputable def denseFirstpathnode0 : Int64 := denseProg.toExecutable.addrOf 2118

/-- `firstpathnode0(lab, ptn, level, numcells, tcnode_parent)` (Clight `nodeSpec … true`):
HexGraphIso's `node true` at `level`. Before the first leaf (`pre = true`, `nsp = false`);
afterwards the statics hold the node's resulting state with `needshortprune` its short-prune
request, the output has gained `Em true level numcells st` (the generators `emit_generator`
writes, through `nv_write`), and the target-cell list `chain'` keeps the first `level - 1`
nodes of `chain` and has at least `level`. `NodeOk` and `Em` are parameters, as in the Clight
`nodeSpec` (`denseNodeOk G` and the re-pinned HexGraphIso run's emitted sequence). -/
def firstpathnode0Spec (Heap : Mem 64 → Prop) {n : Nat}
    (NodeOk : Bool → Nat → Nat → Search n → Prop) (Em : Bool → Nat → Nat → Search n → List Int)
    (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (level numcells : Nat)
    (chain : List TcNode) (O : List UInt8) (d : Nat) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage denseFirstpathnode0 ra
    (fun os t =>
      SysV.Call d (NautyStatics S ctx st true false chain ⋆ OutState os.out O ⋆ Heap ⋆ R) ra t ∧
      t.regs.rdi.toBitVec = S.lab ∧ t.regs.rsi.toBitVec = S.ptn ∧
      t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 numcells ∧
      t.regs.r8.toBitVec = tcParent chain level ∧
      t.rom = denseImage.romMem ∧
      level - 1 ≤ chain.length ∧ 1 ≤ level ∧ level ≤ n ∧ numcells ≤ n ∧
      NodeOk true level numcells st)
    (fun os t os' s =>
      let r := hexNode true ctx level numcells st
      os'.stdin = os.stdin ∧
      (∃ chain' : List TcNode, level ≤ chain'.length ∧
        chain'.take (level - 1) = chain.take (level - 1) ∧
        SysV.Ret d (NautyStatics S ctx r.2 false (exitValue level r.1).2 chain' ⋆
          OutState os'.out (O ++ decimalLines (Em true level numcells st)) ⋆ Heap ⋆ Junk ⋆ R)
          ra t s) ∧
      s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level r.1).1 ∧
      ∀ tg sh, r.1 = .unwind tg sh → tg < level)

end Track4.NautyState
