import Track4.Sparse.Chunks
import Track4.Sp.Lib.Target
import Track4.Sp.Fn.Fmperm

/-!
# `othernode0`: the targets of the `call fmperm`s of the automorphism leaves

The return addresses `addrOf 769` (autoCanon, index 768) and `addrOf 476` (autoFirst, index
475), with their displacements to `fmperm` (`chunk041`, 0x4072c0).
-/

namespace Track4.Sp.Search.Othernode

open Track4.Sparse Track4.Sp.NautyState

section targets
set_option maxRecDepth 100000

theorem ofmpC_target : (letI := chunk019_layout; chunk019.toExecutable.addrOf (765 + 4)) +
    Int64.ofNat 17463 = Track4.Sp.Fn.sparseFmperm := by
  rw [Track4.Sp.Fn.sparseFmperm, ← chunk041_addrOf' 0 (by decide)]
  decide +kernel

theorem ofmpF_target : (letI := chunk019_layout; chunk019.toExecutable.addrOf (472 + 4)) +
    Int64.ofNat 18701 = Track4.Sp.Fn.sparseFmperm := by
  rw [Track4.Sp.Fn.sparseFmperm, ← chunk041_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Sp.Search.Othernode
