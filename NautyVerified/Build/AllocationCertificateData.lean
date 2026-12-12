import NautyVerified.Build.KernelRun
import NautyVerified.Build.Compile
import NautyVerified.Build.BackendToExpr
import NautyVerified.Build.RTLSnapshot
import CompCert4Lean.Driver.ClightCompiler
import NautyVerified.Build.AllocationIndex

/-! Reification instances shared by the per-function allocation certificates. -/
namespace NautyVerified.Build.RefineAllocation

open Lean CompCert4Lean Backend Allocator Lib.Maps Foundation.Numbers.Rocq.Coq

deriving instance ToExpr for X86.Machregs.mreg
deriving instance ToExpr for Locations.slot
deriving instance ToExpr for Locations.loc
instance : ToExpr LTL.node := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for LTL.instruction
instance : ToExpr LTL.bblock := inferInstanceAs (ToExpr (List LTL.instruction))
instance : ToExpr LTL.code := inferInstanceAs (ToExpr (PTree.tree LTL.bblock))
deriving instance ToExpr for LTL.function

deriving instance ToExpr for Variable
deriving instance ToExpr for XInstruction
deriving instance ToExpr for XBlock
deriving instance ToExpr for XFunction
deriving instance ToExpr for Coloring

deriving instance ToExpr for RangeInfo
deriving instance ToExpr for RangeState

deriving instance ToExpr for Liveness

deriving instance ToExpr for SpillCost
deriving instance ToExpr for Interference

-- Cache contents are determined by the stored set and the cache length.
instance : ToExpr ColoringState where
  toTypeExpr := mkConst ``ColoringState
  toExpr s :=
    let active := toExpr s.active
    let cache := mkApp2 (mkConst ``IndexSetCache.ofSet) active (toExpr s.activeCache.val.size)
    mkAppN (mkConst ``ColoringState.mk) #[toExpr s.graph, toExpr s.parents, active, cache,
      toExpr s.simplify, toExpr s.freeze, toExpr s.spill, toExpr s.moves, toExpr s.nodeMoves,
      toExpr s.workMoves, toExpr s.activeMoves, toExpr s.stack, toExpr s.coalesced, toExpr s.degrees]

def colorFuel (f : XFunction) (s : ColoringState) : Nat :=
  let bound := f.variables.size + s.moves.size + 1
  bound * bound * bound

end NautyVerified.Build.RefineAllocation
