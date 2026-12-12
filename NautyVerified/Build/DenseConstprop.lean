import NautyVerified.Build.DenseConstpropIndex

/-! Constant propagation of the dense RTL and the Renumber after it, joined from the
per-function certificates in `DenseConstprop/`, and the context of CSE. -/

namespace NautyVerified.Build.denseRTL

open CompCert4Lean Backend Common.AST

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

certify_va_stage constprop propagated config cp_rm renumbered cpCert Source.dense.names

run_cmd emit `cpRenumbered (.OK (Renumber.transf_program propagated))
def cpRenumbered := program cpRenumbered.defs
kernel_run cpRenumbered_eq : Renumber.transf_program propagated = cpRenumbered

certify_romem cse_rm config cpRenumbered
def cse_dm := prog_defmap cpRenumbered

end NautyVerified.Build.denseRTL
