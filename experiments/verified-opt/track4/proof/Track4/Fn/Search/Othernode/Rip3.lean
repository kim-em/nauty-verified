import Track4.Dense.Chunks
import Track4.Lib.Target
import Track4.Fn.Fmptn

/-!
# `othernode0`: addresses of `chunk019` directives for the classification

RIP-relative operands of the classification and the leaf paths (index 109 on), and the return
address of the `call fmptn` in the prune tail (index 265), with its call target.
-/

namespace Track4.Search.Othernode

open Track4.Dense Track4.NautyState

section
attribute [local instance] chunk019_layout

theorem c19a111 : chunk019.toExecutable.addrOf 111 = 0x4023a9 := by decide +kernel
theorem c19a114 : chunk019.toExecutable.addrOf 114 = 0x4023b8 := by decide +kernel
theorem c19a242 : chunk019.toExecutable.addrOf 242 = 0x4025d7 := by decide +kernel
theorem c19a250 : chunk019.toExecutable.addrOf 250 = 0x4025ea := by decide +kernel
theorem c19a253 : chunk019.toExecutable.addrOf 253 = 0x4025f5 := by decide +kernel
theorem c19a254 : chunk019.toExecutable.addrOf 254 = 0x4025fc := by decide +kernel
theorem c19a255 : chunk019.toExecutable.addrOf 255 = 0x402603 := by decide +kernel
theorem c19a258 : chunk019.toExecutable.addrOf 258 = 0x40260f := by decide +kernel
theorem c19a267 : chunk019.toExecutable.addrOf 267 = 0x402632 := by decide +kernel
theorem c19a268 : chunk019.toExecutable.addrOf 268 = 0x402638 := by decide +kernel
theorem c19a274 : chunk019.toExecutable.addrOf 274 = 0x40264b := by decide +kernel
theorem c19a276 : chunk019.toExecutable.addrOf 276 = 0x402651 := by decide +kernel
theorem c19a277 : chunk019.toExecutable.addrOf 277 = 0x402657 := by decide +kernel
theorem c19a286 : chunk019.toExecutable.addrOf 286 = 0x402676 := by decide +kernel
theorem c19a289 : chunk019.toExecutable.addrOf 289 = 0x402686 := by decide +kernel
theorem c19a294 : chunk019.toExecutable.addrOf 294 = 0x402697 := by decide +kernel
theorem c19a298 : chunk019.toExecutable.addrOf 298 = 0x4026a6 := by decide +kernel
theorem c19a299 : chunk019.toExecutable.addrOf 299 = 0x4026ac := by decide +kernel
theorem c19a302 : chunk019.toExecutable.addrOf 302 = 0x4026b7 := by decide +kernel
theorem c19a308 : chunk019.toExecutable.addrOf 308 = 0x4026ca := by decide +kernel
theorem c19a444 : chunk019.toExecutable.addrOf 444 = 0x4028e7 := by decide +kernel
theorem c19a575 : chunk019.toExecutable.addrOf 575 = 0x402b07 := by decide +kernel

end

section targets
set_option maxRecDepth 100000

/-- The return address of the `call fmptn` in the prune tail (index 265). -/
noncomputable abbrev ofmret : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 266)

theorem ofmptn_target : ofmret + 14564 = Track4.Fn.denseFmptn := by
  rw [Track4.Fn.denseFmptn, ← chunk032_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Search.Othernode
