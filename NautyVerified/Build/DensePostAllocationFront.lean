import NautyVerified.Build.LinearizationProgram
import NautyVerified.Build.DensePostAllocationTunnel

/-! Production linearization and label cleanup for the dense harness. -/

namespace NautyVerified.Build.denseLinear

open Lean Elab Command CompCert4Lean Backend

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
run_cmd
  LinearizationProgram.certifyDefs denseLTL.tunneled (Source.nameLookup Source.dense.names)
    `NautyVerified.Build.denseLTL.tunneled ((← getCurrNamespace) ++ `linearized)

theorem linearized_eq :
    Linearize.transf_program Prototype.enumeration denseLTL.tunneled = .OK denseLinear.linearized := by
  rw [SparseBlockEnumeration.enumeration_eq]
  exact GlobalPass.program_of_defs _ _ defs_eq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
kernel_run cleaned_eq : CleanupLabels.transf_program linearized = cleaned

end NautyVerified.Build.denseLinear
