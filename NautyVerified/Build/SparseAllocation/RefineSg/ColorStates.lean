import NautyVerified.Build.SparseAllocation.RefineSg.GraphData

namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

private def saveRun (name : Name) (f : XFunction) (g : Interference) : Elab.Command.CommandElabM Unit := do
  let initial := initialColoring .empty f g
  let .ok last := colorWorklists .empty f (colorFuel f initial) initial
    | throwError "coloring worklists exhausted the fuel"
  Source.addDef ((← getCurrNamespace) ++ name) (toTypeExpr ColoringState) (toExpr last)

run_cmd saveRun `firstColorState trimmed firstGraph
run_cmd saveRun `lastColorState finalXTL lastGraph

end NautyVerified.Build.RefineAllocation
