import NautyVerified.Build.GraphCertificate
import NautyVerified.Build.SparseAllocation.RefineSg.GraphData

namespace NautyVerified.Build.RefineAllocation

open Lean

set_option maxRecDepth 5000

run_cmd
  GraphCertificate.verify `first_graph_eq config trimmed liveTrimmed
    (← `(config)) (← `(trimmed)) (← `(liveTrimmed)) (← `(firstGraph))

end NautyVerified.Build.RefineAllocation
