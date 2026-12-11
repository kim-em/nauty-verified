import NautyVerified.Build.GraphCertificate
import NautyVerified.Build.SparseAllocation.RefineSg.GraphData

namespace NautyVerified.Build.RefineAllocation

open Lean

set_option maxRecDepth 5000

run_cmd
  GraphCertificate.verify `last_graph_eq config finalXTL liveFinal
    (← `(config)) (← `(finalXTL)) (← `(liveFinal)) (← `(lastGraph))

end NautyVerified.Build.RefineAllocation
