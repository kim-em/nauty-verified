import NautyVerified.Build.BranchTunnel
import NautyVerified.Build.DensePostAllocationFrontData

/-! Production branch tunneling for the dense harness. -/

namespace NautyVerified.Build.denseLTL

open CompCert4Lean Backend

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
kernel_rfl tunneled_defs : BranchTunnel.globals denseLTL.program.prog_defs = some tunneled.prog_defs

/-- The production tunneling pass returns the concrete program used by linearization. -/
theorem tunneled_eq : Tunneling.tunnel_program denseLTL.program = tunneled :=
  BranchTunnel.program_of_globals denseLTL.program tunneled tunneled_defs rfl rfl

end NautyVerified.Build.denseLTL
