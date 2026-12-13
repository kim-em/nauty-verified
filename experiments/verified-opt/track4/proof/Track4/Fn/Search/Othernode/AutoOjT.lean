import Track4.Dense.Chunks
import Track4.Lib.Target
import Track4.Fn.Orbjoin

/-!
# `othernode0`: the targets of the `call orbjoin`s of the automorphism leaves

The return addresses `addrOf 781` (autoCanon, index 780) and `addrOf 490` (autoFirst, index 489),
with their displacements to `orbjoin` (`chunk031`, 0x405e50).
-/

namespace Track4.Search.Othernode

open Track4.Dense Track4.NautyState

section targets
set_option maxRecDepth 100000

/-- The return address of the `autoCanon` leaf's `call orbjoin` (index 780). -/
noncomputable abbrev ojretC : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 781)
/-- The return address of the `autoFirst` leaf's `call orbjoin` (index 489). -/
noncomputable abbrev ojretF : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 490)

theorem ojC_target : ojretC + Int64.ofNat 12250 = Track4.Fn.denseOrbjoin := by
  rw [Track4.Fn.denseOrbjoin, ← chunk031_addrOf' 0 (by decide)]
  decide +kernel

theorem ojF_target : ojretF + Int64.ofNat 13480 = Track4.Fn.denseOrbjoin := by
  rw [Track4.Fn.denseOrbjoin, ← chunk031_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Search.Othernode
