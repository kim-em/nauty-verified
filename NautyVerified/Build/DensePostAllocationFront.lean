import NautyVerified.Build.LinearizationProgram
import NautyVerified.Build.DensePostAllocationTunnel

/-! Production linearization and label cleanup for the dense harness. -/

namespace NautyVerified.Build.denseLinear

open Lean Elab Command CompCert4Lean Backend

run_cmd
  LinearizationProgram.certifyDefs denseLTL.tunneled (Source.nameLookup Source.dense.names)
    `NautyVerified.Build.denseLTL.tunneled ((← getCurrNamespace) ++ `linearized)

theorem linearized_eq :
    Linearize.transf_program false Prototype.enumeration denseLTL.tunneled = .OK denseLinear.linearized := by
  rw [SparseBlockEnumeration.enumeration_eq]
  exact GlobalPass.program_of_defs _ _ defs_eq

kernel_run cleaned_eq : CleanupLabels.transf_program linearized = cleaned

end NautyVerified.Build.denseLinear
