import NautyVerified.Build.AllocationProgram
import NautyVerified.Build.DenseAllocation
import NautyVerified.Build.DenseLTL

namespace NautyVerified.Build.denseLTL

open Lean Elab Command CompCert4Lean Backend Common.AST

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
run_cmd
  AllocationProgram.certifyDefs denseRTL.live (Source.nameLookup Source.dense.names)
    `NautyVerified.Build.denseRTL.live (← getCurrNamespace) (pure ∘ DenseAllocations.certificateName)

/-- The production register allocator and validator return this concrete LTL
program for the complete retained dense RTL, including every global in order. -/
theorem allocation_eq :
    Allocation.transf_program config (Allocator.regalloc config .empty) denseRTL.live = .OK program :=
  GlobalPass.program_of_defs denseRTL.live defs defs_eq

end NautyVerified.Build.denseLTL
