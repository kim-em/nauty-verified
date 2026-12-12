import NautyVerified.Build.SparseConstpropIndex

/-! Constant propagation of the sparse RTL and the Renumber after it, joined from the
per-function certificates in `SparseConstprop/`, and the context of CSE. -/

namespace NautyVerified.Build.sparseRTL

open CompCert4Lean Backend Common.AST

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

certify_va_stage constprop propagated config cp_rm renumbered cpCert Source.sparse.names

run_cmd emit `cpRenumbered (.OK (Renumber.transf_program propagated))
def cpRenumbered := program cpRenumbered.defs
kernel_run cpRenumbered_eq : Renumber.transf_program propagated = cpRenumbered

certify_romem cse_rm config cpRenumbered
def cse_dm := prog_defmap cpRenumbered

end NautyVerified.Build.sparseRTL
