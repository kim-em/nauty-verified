import Track4.Sp.Fn.TargetcellSg.K190

/-!
# `targetcell_sg`: the contract

`TargetcellSgC` from `targetcell_sg_of_k190` (the entry, the hint and scan paths, the
allocations, the memsets and the set-up of the joins) and `k190` (the joins, the final loop and
the exit at index 260).

Since track 3's sparse iteration 1 the `targetcell` slot holds `t3s_targetcell` (`0x40d730`,
`targetcellSgA`); gcc's `targetcell_sg` stays at `0x409610` (`oldTargetcellSgA`) as the fallback
of `t3s_targetcell`'s guard. `T3sTargetcellSpec` is the statement that remains to be proved
about the new routine (`Track3.SpTargetcell`).
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

namespace Track4.Sp.Fn
open Track4.SparseDispatch (SgLoc TargetcellSgC targetcellSgA oldTargetcellSgA)

/-- **The contract of gcc's `targetcell_sg`** (`TargetcellSgC` at `0x409610`). -/
theorem sparse_targetcell_sg_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    TargetcellSgC (Int64.ofInt oldTargetcellSgA) G sg L lab ptn labv ptnv level tcLevel hint M
      snSz sn R ra :=
  TargetcellSg.targetcell_sg_of_k190 G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra
    fun _ _ _ _ _ heq => TargetcellSg.k190 heq

end Track4.Sp.Fn

namespace Track3.SpTargetcell
open Track4.SparseDispatch (SgLoc TargetcellSgC targetcellSgA oldTargetcellSgA)

/-- **The proof obligation of track 3's sparse iteration 1**: `t3s_targetcell` (chunk070,
`0x40d730`, the `targetcell` slot's value `targetcellSgA`) meets the slot's unchanged contract
`TargetcellSgC`, given gcc's `targetcell_sg`'s contract at `0x409610` for the same arguments
(`hold`, which its guard falls back to). To be proved as
`Track3.SpTargetcell.sparse_t3s_targetcell_spec : T3sTargetcellSpec`; until then
`Track4.Sp.Dispatch.sparseDispatchFull` takes it as a hypothesis. -/
def T3sTargetcellSpec : Prop :=
  ∀ {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int)
    (R : Mem 64 → Prop) (ra : Int64),
    (hold : TargetcellSgC (Int64.ofInt oldTargetcellSgA) G sg L lab ptn labv ptnv level tcLevel
      hint M snSz sn R ra) →
    TargetcellSgC (Int64.ofInt targetcellSgA) G sg L lab ptn labv ptnv level tcLevel hint M snSz
      sn R ra

end Track3.SpTargetcell
