import Track4.Lib.NautyStateSpec
import Track4.Lib.Memset
import NautyVerified.Spec.RefineFuel
import Track4.Shared.Lib.Refine

/-!
# The common contract of `refine` and `refine1`

`refine(g, lab, ptn, level, numcells, count, active, code, m, n)` (naugraph.c, general `m`,
`0x407d10`) and `refine1` (`m = 1`, `0x4087e0`) have the same contract, the Clight
`refineSpec` (`NautyVerified/Proofs/Refine/Satisfies.lean`) over Kraken memory: started from
HexGraphIso's state `initSt lab ptn active numcells`, they leave memory holding
`Hex.GraphIso.Nauty.refine ctx level lab ptn active numcells`: its `lab`, `ptn`, active set and
cell count, and its code in `*code`. naugraph.c's three `DYNALLSTAT` work arrays (`workperm`,
`workset`, `bucket`) may be reallocated from the heap (`NaugraphAt`); `count` is scratch.

Arguments: `g` `rdi`, `lab` `rsi`, `ptn` `rdx`, `level` `ecx`, `numcells` `r8`, `count` `r9`;
on the stack `active` (`rsp + 8`), `code` (`rsp + 16`), `m` (`rsp + 24`), `n` (`rsp + 32`).

The cached work blocks are `NautyState.NaugraphAt`'s `DynBlock`s, whose non-negative sizes and
no-wrap bound gcc's unsigned size compares and `EMPTYSET(workset, m)` guard
(`workset < workset + 8 m`) need.
-/

namespace Track4.RefineC

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt)
open Track4.Dense Track4.NautyState

/-- HexGraphIso's state at `refine`'s entry (Clight `initSt`). -/
def initSt {n : Nat} (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) : RefineSt n :=
  { lab, ptn, active, numcells, hint := 0, maxpos := 0, longcode := numcells }

/-- What `refine` reads and writes, holding the state `st` (`lab`, `ptn`, `*numcells`,
`active`), with the graph and naugraph.c's statics. `count` (`n` ints) is scratch. -/
def RefineMem {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat)
    (pl pp pnc pcnt pact : BitVec 64) (st : RefineSt n) (dnSz dn : Int) : Mem 64 → Prop :=
  GraphAt g M gw ctx.g ⋆ CellsAt 4 pl (arrInt st.lab) n ⋆ CellsAt 4 pp (arrInt st.ptn) n ⋆
    cell 4 pnc st.numcells ⋆ Owned (4 * n) pcnt ⋆ SetAt pact M st.active ⋆ NaugraphAt dnSz dn

/-- **The contract of `refine` and `refine1`** at `entry`, with `d` bytes of stack: memory goes
from `initSt lab ptn active numcells` to HexGraphIso's `refine ctx level lab ptn active
numcells`, whose code is stored at `code`. Nothing else changes but the heap and abandoned work
blocks (`Junk`); no system call. naugraph.c's `bit[]` is read from `.rodata`. -/
def RefineContract (entry : Int64) (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
    (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage entry ra
    (fun _ t =>
      SysV.Call d (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
        (RefineMem ctx g gw M pl pp pnc pcnt pact (initSt lab ptn active numcells) dnSz dn ⋆
          Owned 4 pcode ⋆ Heap ⋆ R)) ra t ∧
      t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.r8.toBitVec = pnc ∧ t.regs.r9.toBitVec = pcnt ∧
      t.rom = denseImage.romMem ∧ Absent 0x40dba0#64 512 t.dmem ∧
      RefinePre n M level lab ptn numcells)
    (fun os t os' s =>
      let r := Hex.GraphIso.Nauty.refine ctx level lab ptn active numcells
      os' = os ∧
      SysV.Ret d (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
        (RefineMem ctx g gw M pl pp pnc pcnt pact r dnSz dn ⋆
          cell 4 pcode r.longcode ⋆ Heap ⋆ Junk ⋆ R)) ra t s)

end Track4.RefineC
