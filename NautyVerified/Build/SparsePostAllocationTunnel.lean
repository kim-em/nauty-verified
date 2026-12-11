import NautyVerified.Build.BranchTunnel
import NautyVerified.Build.SparsePostAllocationFrontData

/-! Production branch tunneling for the sparse harness. -/

namespace NautyVerified.Build.sparseLTL

open CompCert4Lean Backend

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
kernel_rfl tunneled_defs : BranchTunnel.globals sparseLTL.program.prog_defs = some tunneled.prog_defs

/-- The production tunneling pass returns the concrete program used by linearization. -/
theorem tunneled_eq : Tunneling.tunnel_program sparseLTL.program = tunneled :=
  BranchTunnel.program_of_globals sparseLTL.program tunneled tunneled_defs rfl rfl

end NautyVerified.Build.sparseLTL
