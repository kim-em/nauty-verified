import Track4.Sp.Fn.Nauty.Frame

/-!
# `nauty()` after `firstpathnode0`: the interface

The back half of `nauty()`'s body starts at `firstpathnode0`'s return address (index 599,
`0x404814`). `BackFr t0 ra sb ws pc M n fv` says that the frame `fv` (at `t0.rsp - 136`, `t0`
`nauty()`'s entry state) still holds the return address `ra`, the six stack arguments and the
entry's callee-saved registers, so that the epilogue restores them.
-/

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop
open Kraken.X64 Kraken.X64.Stack

/-- The frame facts the epilogue needs: the return address, the stack arguments and the saved
registers of the entry state `t0`. -/
structure BackFr (t0 : MachineData) (ra : Int64) (sb ws pc : BitVec 64) (M n : Nat)
    (fv : FrF → Int) : Prop where
  ret : fv .ret = ra.toBitVec.toInt
  aSb : fv .aSb = ptr sb
  aWs : fv .aWs = ptr ws
  aWsz : (BitVec.ofInt 64 (fv .aWsz)).setWidth 32 = BitVec.ofInt 32 ((2 * wsPairs * M : Nat) : Int)
  aM : (BitVec.ofInt 64 (fv .aM)).setWidth 32 = BitVec.ofInt 32 (M : Int)
  aN : (BitVec.ofInt 64 (fv .aN)).setWidth 32 = BitVec.ofInt 32 (n : Int)
  aPc : fv .aPc = ptr pc
  rbx : fv .sRbx = t0.regs.rbx.toBitVec.toInt
  rbp : fv .sRbp = t0.regs.rbp.toBitVec.toInt
  r12 : fv .sR12 = t0.regs.r12.toBitVec.toInt
  r13 : fv .sR13 = t0.regs.r13.toBitVec.toInt
  r14 : fv .sR14 = t0.regs.r14.toBitVec.toInt
  r15 : fv .sR15 = t0.regs.r15.toBitVec.toInt

/-- The frame `nauty()` hands `firstpathnode0` as the node contract's `R`: its own frame, the
options block, the dispatch vector, `stdout`, anything `Y` (it ends in `Junk`) and the
contract's frame `R0`. -/
abbrev BackR (sp : BitVec 64) (fv : FrF → Int) (outf : Int) (fr : OptF → Int)
    (Y R0 : Mem 64 → Prop) : Mem 64 → Prop :=
  (frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Y ⋆ R0))))

end Track4.Sp.Fn.NautyBody
