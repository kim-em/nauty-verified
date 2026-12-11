import NautyVerified.Build.LinearizationProgram
import NautyVerified.Build.SparsePostAllocationTunnel

/-! Production linearization and label cleanup for the sparse harness. -/

namespace NautyVerified.Build.sparseLinear

open Lean Elab Command CompCert4Lean Backend

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
run_cmd
  LinearizationProgram.certifyDefs sparseLTL.tunneled (Source.nameLookup Source.sparse.names)
    `NautyVerified.Build.sparseLTL.tunneled ((← getCurrNamespace) ++ `linearized)

theorem linearized_eq :
    Linearize.transf_program Prototype.enumeration sparseLTL.tunneled = .OK sparseLinear.linearized := by
  rw [SparseBlockEnumeration.enumeration_eq]
  exact GlobalPass.program_of_defs _ _ defs_eq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
kernel_run cleaned_eq : CleanupLabels.transf_program linearized = cleaned

end NautyVerified.Build.sparseLinear
