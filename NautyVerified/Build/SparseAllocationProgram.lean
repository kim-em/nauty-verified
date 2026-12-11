import NautyVerified.Build.AllocationProgram
import NautyVerified.Build.SparseAllocation
import NautyVerified.Build.SparseLTL

namespace NautyVerified.Build.sparseLTL

open Lean Elab Command CompCert4Lean Backend Common.AST

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
run_cmd
  let saved ← liftCoreM SparseAllocationIndex.certificates
  AllocationProgram.certifyDefs sparseRTL.live (Source.nameLookup Source.sparse.names)
    `NautyVerified.Build.sparseRTL.live (← getCurrNamespace) fun key => do
      let some cert := saved.find? (SparseAllocationIndex.globalPrefix ++ key)
        | throwError "missing allocation certificate for {key}"
      return cert

/-- The production register allocator and validator return this concrete LTL
program for the complete retained sparse RTL, including every global in order. -/
theorem allocation_eq :
    Allocation.transf_program config (Allocator.regalloc config .empty) sparseRTL.live = .OK program :=
  GlobalPass.program_of_defs sparseRTL.live defs defs_eq

end NautyVerified.Build.sparseLTL
