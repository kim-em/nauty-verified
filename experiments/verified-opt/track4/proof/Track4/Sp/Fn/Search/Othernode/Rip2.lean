import Track4.Sparse.Chunks
import Track4.Sp.Lib.Target

/-!
# `othernode0`: more addresses of `chunk019` directives

RIP-relative operands of the target-cell choice (index 103 to 108) and the two return addresses
of the `call maketargetcell`s (561, unhinted; 632, hinted), with their call targets.
-/

namespace Track4.Sp.Search.Othernode

open Track4.Sparse Track4.Sp.NautyState

section
attribute [local instance] chunk019_layout

theorem c19a105 : chunk019.toExecutable.addrOf 105 = 0x4023df := by decide +kernel
theorem c19a107 : chunk019.toExecutable.addrOf 107 = 0x4023eb := by decide +kernel

end

section targets
set_option maxRecDepth 100000

/-- The return address of the unhinted `call maketargetcell` (index 561). -/
noncomputable abbrev omret : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 561)

/-- The return address of the hinted `call maketargetcell` (index 632). -/
noncomputable abbrev omret' : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 632)

theorem omtc_target : omret + 13647 = sparseMaketargetcell := by
  rw [sparseMaketargetcell, ← chunk033_addrOf' 0 (by decide)]
  decide +kernel

theorem omtc_target' : omret' + 13366 = sparseMaketargetcell := by
  rw [sparseMaketargetcell, ← chunk033_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Sp.Search.Othernode
