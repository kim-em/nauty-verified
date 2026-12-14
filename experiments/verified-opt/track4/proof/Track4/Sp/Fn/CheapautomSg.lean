import Track4.Sp.Fn.Cheapautom
import Track4.Lib.SparseDispatch

/-!
# `cheapautom_sg` meets `CheapautomSgC`

`cheapautom_sg` (nausparse.c, chunk 50 at `0x409530`) is byte-identical to the dense
`cheapautom` up to its address; `Track4.Sp.Fn.Cheapautom` is the script port of the dense proof.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

namespace Track4.Sp.Fn

open Track4.Sparse

section entries
set_option maxRecDepth 100000

/-- `cheapautom_sg`'s entry is `dispatch_sparse`'s slot value. -/
theorem entry_cheapautomSg :
    sparseCheapautom = Int64.ofInt Track4.SparseDispatch.cheapautomSgA := by
  rw [sparseCheapautom, ← chunk050_addrOf' 0 (by decide)]
  letI := chunk050_layout; decide

end entries

/-- **`cheapautom_sg`** meets its dispatch contract `CheapautomSgC`. -/
theorem sparse_cheapautom_sg_spec (ptn : Array Nat) (level n : Nat) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    Track4.SparseDispatch.CheapautomSgC (Int64.ofInt Track4.SparseDispatch.cheapautomSgA)
      ptn level n p R ra := by
  rw [← entry_cheapautomSg]
  exact sparse_cheapautom_spec ptn level n p R ra

end Track4.Sp.Fn
