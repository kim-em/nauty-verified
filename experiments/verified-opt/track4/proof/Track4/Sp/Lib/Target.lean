import Track4.Sp.Lib.Link
import Track4.Sp.Lib.Memset
import Track4.Lib.SparseDispatch
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `maketargetcell`'s contract in the sparse image (model layer, hand-maintained)

Not a port of `Lib/Target.lean` (that would duplicate `TBounds` and the naugraph-specific `TArgs`
as new constants `TargetcellSgC` does not use). `targetcell_sg`'s contract is
`Lib/SparseDispatch.lean`'s `TargetcellSgC` (memory `TArgsS`, bounds the dense `TBounds`), its
depth `targetcellSgD`; this module re-exports them into `Track4.Sp.NautyState` and states
`maketargetcell`'s arguments (`MArgs`) and contract (`maketargetcellContract`) with the sparse
graph (`SgAt sg L G`), nausparse.c's statics (`NausparseAt snSz sn`) and the stack pointer
argument `targetcellA` (`targetcell_sg`, `0x409610`).

The contract differs from the dense one in:
* the reservation is `112 + targetcellSgD` (`maketargetcell`'s 112 bytes and `targetcell_sg`'s);
* the model is `Track4.Sp.Hx.maketargetcell G` (`targetcell_sg`'s `Sparse.targetcell`);
* "a nontrivial cell" is `bcount ptnv level n < n` with `labv` a permutation (what
  `Sparse.targetcell_nontrivial` needs), not `∃ x < n, level < ptnv[x]!`;
* no `Absent` for a graph `bit[]` (`targetcell_sg`'s contract reads none); `maketargetcell`
  itself reads nautil.c's `bit[]` (`Absent nautilBit 512`).
-/

namespace Track4.Sp.NautyState

open Std Std.ExtHashMap
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Kraken.Stack (Owned)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sparse
open Track4.SparseDispatch (NausparseAt HeapS)

export Track4.NautyState (TBounds)
export Track4.SparseDispatch (TArgsS TargetcellSgC targetcellSgD targetcellSgA)

/-- `TArgsS` with the allocator as `Heap` (`Sp/Lib/Heap.lean`'s, definitionally `HeapS`). -/
theorem TArgsS_heap {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) :
    TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R =
      ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆ (ArgInt (r + 24) n ⋆
        (SgAt sg L G ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NausparseAt snSz sn ⋆
          (Heap ⋆ R)))))) := rfl

/-- `maketargetcell`'s entry in the sparse image (chunk 33, `0x406070`). -/
noncomputable def sparseMaketargetcell : Int64 := sparseProg.toExecutable.addrOf 5445

/-- `maketargetcell`'s arguments in memory (entry `rsp` `r`): the seven stack arguments
(`cellpos`, `tc_level`, `digraph`, `hint`, the `targetcell` pointer (`targetcell_sg`), `m`, `n`),
the two result cells holding `sz` and `pos`, the target-cell words `tw` and `targetcell_sg`'s
data (`TArgsS`'s). -/
def MArgs {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (dg hint : Int)
    (tcell : BitVec 64) (tw : Nat → BitVec 64) (psz ppos : BitVec 64) (sz pos : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell 8 (r + 8) (ptr ppos) ⋆ (ArgInt (r + 16) tcLevel ⋆ (ArgInt (r + 24) dg ⋆
    (ArgInt (r + 32) hint ⋆ (cell 8 (r + 40) targetcellA ⋆ (ArgInt (r + 48) M ⋆
    (ArgInt (r + 56) n ⋆ (CellsAt 8 tcell (words tw) M ⋆ (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆
    (SgAt sg L G ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NausparseAt snSz sn ⋆
      (Heap ⋆ R)))))))))))))

/-- `maketargetcell(g, lab, ptn, level, tcell, tcellsize, cellpos, tc_level, digraph, hint,
targetcell, m, n)` with `targetcell = targetcell_sg`: `(i, W, k) = Hx.maketargetcell G labv ptnv
level tcLevel hint`; `tcell` ends as words representing `W`, `*tcellsize = k`, `*cellpos = i`.
The partition has a nontrivial cell (`bcount ptnv level n < n`), `labv` is a permutation. -/
def maketargetcellContract {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (dg hint : Int) (tcell : BitVec 64) (tw : Nat → BitVec 64) (psz ppos : BitVec 64)
    (sz pos : Int) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage sparseMaketargetcell ra
    (fun _ t =>
      SysV.Call (112 + targetcellSgD) (MArgs t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level
        tcLevel dg hint tcell tw psz ppos sz pos M snSz sn R) ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = lab ∧ t.regs.rdx.toBitVec = ptn ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.r8.toBitVec = tcell ∧ t.regs.r9.toBitVec = psz ∧
      t.rom = sparseImage.romMem ∧ Absent nautilBit 512 t.dmem ∧
      TBounds n M level tcLevel hint ∧ tcell.toNat + 8 * M < 2 ^ 64 ∧
      labv.toList.Perm (List.range n) ∧ Hex.GraphIso.Nauty.bcount ptnv level n < n)
    (fun os t os' s => os' = os ∧
      let r := Track4.Sp.Hx.maketargetcell G labv ptnv level tcLevel hint
      ∃ tw' : Nat → BitVec 64, SetRep tw' M r.2.1 ∧
        SysV.Ret (112 + targetcellSgD) (MArgs t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level
          tcLevel dg hint tcell tw' psz ppos r.2.2 r.1 M snSz sn R) ra t s)

end Track4.Sp.NautyState
