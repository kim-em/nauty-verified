import NautyVerified.Build.SparseAllocation.RefineSg.Ranges

namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Allocator Backend

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  let .ok (ranges, params, ins) := splitLiveRanges rtl types | throwError "live-range splitting failed"
  let ns ← getCurrNamespace
  Source.addDef (ns ++ `splitRanges) (toTypeExpr RangeState) (toExpr ranges)
  Source.addDef (ns ++ `splitParams) (toTypeExpr IndexMap) (toExpr params)
  Source.addDef (ns ++ `splitInstructions) (toTypeExpr (Array (RTL.node × RTL.instruction))) (toExpr ins)

end NautyVerified.Build.RefineAllocation
