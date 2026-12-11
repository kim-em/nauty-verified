import NautyVerified.Build.ColorWorkReject
import NautyVerified.Build.KernelRun
import NautyVerified.Build.AllocationIndex

namespace NautyVerified.Build.ColorWorkRejectCertificate
open Lean Elab Command CompCert4Lean Allocator ColorWorkState ColorWorkReject

/-- Determine the maximal prefix in which each selected move returns to the active set. -/
def streak (e : Layout) (s : ColorWorkState.State) : List Nat × Moves := Id.run do
  let mut ms := []
  let mut p := (s.workMoves, s.activeMoves)
  if s.queues.simplify.min?.isSome then return ([], p)
  for _ in [:s.workMoves.size] do
    let some m := p.1.min? | break
    if !rejects e s m then break
    ms := m :: ms
    p := push p m
  return (ms.reverse, p)

def firstSimple (s : ColorWorkState.State) := s.queues.simplify.min?

def play (p : List Nat × Moves) := moves p.1 p.2

/-- Save only the changed sets. The graph and all other fields refer to the previous checkpoint. -/
def verify (name : Name) (ms : List Nat) (p : Moves) (layout src : Term) : CommandElabM (Term × Term) := do
  let ns ← getCurrNamespace
  let ref := fun k => Source.rootIdent (ns ++ name ++ k)
  let id := fun k => mkIdent (name ++ k)
  let save {α : Type} [ToExpr α] (k : Name) (x : α) := liftCoreM <| addDecl <| .defnDecl {
    name := ns ++ name ++ k, levelParams := [], type := toTypeExpr α, value := toExpr x,
    hints := .abbrev, safety := .safe }
  save `indices ms
  save `output p
  let idx := ref `indices
  let out := ref `output
  elabCommand (← `(noncomputable def $(id `state) := assign $src $out))
  elabCommand (← `(kernel_run $(id `empty) : firstSimple $src = none))
  elabCommand (← `(kernel_rfl $(id `test) : ($idx).all (rejects $layout $src) = true))
  elabCommand (← `(kernel_run $(id `queue) : play ($idx, ($src).workMoves, ($src).activeMoves) = some $out))
  elabCommand (← `(theorem $(id `checked) :
    ColorWorkReplay.run (fastStep $layout) $(quote ms.length) $src = some $(ref `state) :=
      replay $layout $src $idx _ $out $(ref `empty) $(ref `queue) $(ref `test)))
  return (ref `state, ref `checked)

end NautyVerified.Build.ColorWorkRejectCertificate
