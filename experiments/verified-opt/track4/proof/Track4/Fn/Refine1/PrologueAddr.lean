import Track4.Fn.Refine1.Common

/-!
# Addresses of `refine1`'s prologue

The `rip`-relative operands of the prologue (naugraph.c's statics `workperm_sz`, `workperm`,
`bucket_sz`, `bucket`) and its `call` targets (`nauty_zalloc`, `free`) in the dense image.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64

namespace Track4.Fn.Refine1.Pro

open Track4.Dense Track4.Fn.Refine1 Track4.Fn

/-! ## Addresses -/

/-- The `rip`-relative operands (naugraph.c's statics) and the `call` targets, for the layout
`A`. -/
structure Rip (A : Nat → Int64) : Prop where
  r9 : (A 9 + 162741).toBitVec = 0x4303b0#64
  r22 : (A 22 + 162676).toBitVec = 0x4303b0#64
  r24 : (A 24 + 162672).toBitVec = 0x4303b8#64
  r30 : (A 30 + 162622).toBitVec = 0x4303a0#64
  r568 : (A 568 + 160546).toBitVec = 0x4303a0#64
  r570 : (A 570 + 160542).toBitVec = 0x4303a8#64
  r578 : (A 578 + 160513).toBitVec = 0x4303a8#64
  r585 : (A 585 + 160505).toBitVec = 0x4303b8#64

set_option maxHeartbeats 0 in
theorem rip049 : Rip A049 := by
  unfold A049
  rw [chunk049_exe]
  constructor <;> decide +kernel

theorem zalloc_entry : (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) = 0x402020 := by
  decide +kernel

theorem free_entry : (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) = 0x401e20 := by
  decide +kernel

theorem call22 : A049 23 + -26657 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide), zalloc_entry, A049, chunk049_exe]
  decide +kernel

theorem call568 : A049 569 + -28771 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide), zalloc_entry, A049, chunk049_exe]
  decide +kernel

theorem call578 : A049 579 + -29324 = denseFree := by
  rw [denseFree, ← chunk008_addrOf' 0 (by decide), free_entry, A049, chunk049_exe]
  decide +kernel

theorem call585 : A049 586 + -29348 = denseFree := by
  rw [denseFree, ← chunk008_addrOf' 0 (by decide), free_entry, A049, chunk049_exe]
  decide +kernel

end Track4.Fn.Refine1.Pro
