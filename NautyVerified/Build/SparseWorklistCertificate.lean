import NautyVerified.Build.ColorWorkShards
import NautyVerified.Build.SparseColorStart

namespace NautyVerified.Build.SparseWorklistCertificate

open Lean Elab Command CompCert4Lean Allocator ColorWorkVector ColorWorkState

private def transitions (e : Layout) (s : ColorWorkState.State) (budget : Nat) : Except String Nat := do
  let mut current := s
  for n in [:budget] do
    let some next := fastStep e current | return n
    current := next
  throw "coloring worklist did not stop within the production fuel"

/-- Replay the worklist using the checked layout and initial state for this round. -/
def verify (name : Name) (f : XFunction) (init : SparseColorStart.CheckedStart) (fn graph terminal : Term) :
    CommandElabM Unit := do
  let e := init.layout
  let s := init.state
  let budget := RefineAllocation.colorFuel f (s.toState e)
  let .ok n := transitions e s budget | throwError "{name}: coloring worklist exhausted its fuel"
  let lt := init.output.ref `layout
  let st := init.output.ref `start
  let shards : ColorWorkShards.Plan := ⟨name ++ `bounds, [(n,name ++ `steps)]⟩
  shards.saveBounds e s st
  shards.checkTo n e s lt st
  shards.endpoint (name ++ `end) budget lt st fn terminal
  shards.finish name budget lt st fn graph terminal (init.output.ref `valid) (init.output.ref `start_eq) (name ++ `end)

end NautyVerified.Build.SparseWorklistCertificate
