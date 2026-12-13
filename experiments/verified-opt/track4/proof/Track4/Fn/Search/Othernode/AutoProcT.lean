import Track4.Dense.Chunks
import Track4.Lib.Target
import Track4.Fn.Fmperm

/-!
# `othernode0`: the targets of the `call fmperm`s of the automorphism leaves

The return addresses `addrOf 769` (autoCanon, index 768) and `addrOf 476` (autoFirst, index
475), with their displacements to `fmperm` (`chunk041`, 0x407270).
-/

namespace Track4.Search.Othernode

open Track4.Dense Track4.NautyState

section targets
set_option maxRecDepth 100000

theorem ofmpC_target : (letI := chunk019_layout; chunk019.toExecutable.addrOf (765 + 4)) +
    Int64.ofNat 17463 = Track4.Fn.denseFmperm := by
  rw [Track4.Fn.denseFmperm, ← chunk041_addrOf' 0 (by decide)]
  decide +kernel

theorem ofmpF_target : (letI := chunk019_layout; chunk019.toExecutable.addrOf (472 + 4)) +
    Int64.ofNat 18701 = Track4.Fn.denseFmperm := by
  rw [Track4.Fn.denseFmperm, ← chunk041_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Search.Othernode
