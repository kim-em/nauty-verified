import Track4.Sparse.Chunks
import Track4.Sp.Lib.Target
import Track4.Sp.Fn.Fmptn

/-!
# `othernode0`: addresses of `chunk019` directives for the classification

RIP-relative operands of the classification and the leaf paths (index 109 on), and the return
address of the `call fmptn` in the prune tail (index 265), with its call target.
-/

namespace Track4.Sp.Search.Othernode

open Track4.Sparse Track4.Sp.NautyState

section
attribute [local instance] chunk019_layout

theorem c19a111 : chunk019.toExecutable.addrOf 111 = 0x4023f9 := by decide +kernel
theorem c19a114 : chunk019.toExecutable.addrOf 114 = 0x402408 := by decide +kernel
theorem c19a242 : chunk019.toExecutable.addrOf 242 = 0x402627 := by decide +kernel
theorem c19a250 : chunk019.toExecutable.addrOf 250 = 0x40263a := by decide +kernel
theorem c19a253 : chunk019.toExecutable.addrOf 253 = 0x402645 := by decide +kernel
theorem c19a254 : chunk019.toExecutable.addrOf 254 = 0x40264c := by decide +kernel
theorem c19a255 : chunk019.toExecutable.addrOf 255 = 0x402653 := by decide +kernel
theorem c19a258 : chunk019.toExecutable.addrOf 258 = 0x40265f := by decide +kernel
theorem c19a267 : chunk019.toExecutable.addrOf 267 = 0x402682 := by decide +kernel
theorem c19a268 : chunk019.toExecutable.addrOf 268 = 0x402688 := by decide +kernel
theorem c19a274 : chunk019.toExecutable.addrOf 274 = 0x40269b := by decide +kernel
theorem c19a276 : chunk019.toExecutable.addrOf 276 = 0x4026a1 := by decide +kernel
theorem c19a277 : chunk019.toExecutable.addrOf 277 = 0x4026a7 := by decide +kernel
theorem c19a286 : chunk019.toExecutable.addrOf 286 = 0x4026c6 := by decide +kernel
theorem c19a289 : chunk019.toExecutable.addrOf 289 = 0x4026d6 := by decide +kernel
theorem c19a294 : chunk019.toExecutable.addrOf 294 = 0x4026e7 := by decide +kernel
theorem c19a298 : chunk019.toExecutable.addrOf 298 = 0x4026f6 := by decide +kernel
theorem c19a299 : chunk019.toExecutable.addrOf 299 = 0x4026fc := by decide +kernel
theorem c19a302 : chunk019.toExecutable.addrOf 302 = 0x402707 := by decide +kernel
theorem c19a308 : chunk019.toExecutable.addrOf 308 = 0x40271a := by decide +kernel
theorem c19a444 : chunk019.toExecutable.addrOf 444 = 0x402937 := by decide +kernel
theorem c19a575 : chunk019.toExecutable.addrOf 575 = 0x402b57 := by decide +kernel

end

section targets
set_option maxRecDepth 100000

/-- The return address of the `call fmptn` in the prune tail (index 265). -/
noncomputable abbrev ofmret : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 266)

theorem ofmptn_target : ofmret + 14564 = Track4.Sp.Fn.sparseFmptn := by
  rw [Track4.Sp.Fn.sparseFmptn, ← chunk032_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Sp.Search.Othernode
