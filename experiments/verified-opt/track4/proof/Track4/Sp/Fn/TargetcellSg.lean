import Track4.Sp.Fn.TargetcellSg.K190

/-!
# `targetcell_sg`: the contract

`TargetcellSgC` from `targetcell_sg_of_k190` (the entry, the hint and scan paths, the
allocations, the memsets and the set-up of the joins) and `k190` (the joins, the final loop and
the exit at index 260).
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

namespace Track4.Sp.Fn
open Track4.SparseDispatch (SgLoc TargetcellSgC targetcellSgA)

/-- **The contract of `targetcell_sg`** (`TargetcellSgC`). -/
theorem sparse_targetcell_sg_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    TargetcellSgC (Int64.ofInt targetcellSgA) G sg L lab ptn labv ptnv level tcLevel hint M snSz sn
      R ra :=
  TargetcellSg.targetcell_sg_of_k190 G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra
    fun _ _ _ _ _ heq => TargetcellSg.k190 heq

end Track4.Sp.Fn
