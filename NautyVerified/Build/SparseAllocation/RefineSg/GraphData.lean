import NautyVerified.Build.SparseAllocation.RefineSg.FirstLiveness
import NautyVerified.Build.SparseAllocation.RefineSg.LastLiveness

namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  let ns ← getCurrNamespace
  Source.addDef (ns ++ `firstGraph) (toTypeExpr Interference)
    (toExpr (buildInterference config trimmed liveTrimmed))
  Source.addDef (ns ++ `lastGraph) (toTypeExpr Interference)
    (toExpr (buildInterference config finalXTL liveFinal))

end NautyVerified.Build.RefineAllocation
