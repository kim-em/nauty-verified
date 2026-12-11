import NautyVerified.Build.ColorWorkReplay
import NautyVerified.Build.ColorWorkRejectCertificate
import NautyVerified.Build.ColorWorkSnapshot
import NautyVerified.Build.AllocationCertificateData

namespace NautyVerified.Build.ColorWorkCertificate

open Lean Elab Command CompCert4Lean Allocator ColorWorkState ColorWorkVector

def group (p : Layout × Nat × ColorWorkState.State) :=
  ColorWorkReplay.run (fastStep p.1) p.2.1 p.2.2

private def expression (s : Term) : CommandElabM Expr := liftTermElabM do
  let t ← Term.elabTerm s (some (mkConst ``ColorWorkState.State))
  instantiateMVars t

def next (p : Layout × ColorWorkState.State) := fastStep p.1 p.2

/-- The native run supplies the boundaries of independently checkable intervals. -/
def edges (name : Name) (e : Layout) (s₀ : ColorWorkState.State) (initial : Term) (cuts : List Nat) : CommandElabM Unit := do
  let ns := (← getCurrNamespace) ++ name
  let base ← expression initial
  let mut cache : ColorWorkSnapshot.Cache := {}
  for k in cuts do
    let some st := ColorWorkReplay.run (fastStep e) k s₀ | throwError "worklist stopped before boundary {k}"
    cache ← ColorWorkSnapshot.save ns (ns ++ .str .anonymous s!"s{k}") base st cache

/-- Check one exact interval. Its start and end are shared declarations across modules. -/
def interval (name : Name) (e : Layout) (s₀ : ColorWorkState.State) (layout base initial target : Term)
    (offset count : Nat) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun n => mkIdent (name ++ n)
  let ref := fun n => Source.rootIdent (ns ++ name ++ n)
  let initialExpr ← expression base
  let some start := ColorWorkReplay.run (fastStep e) offset s₀ | throwError "invalid offset {offset}"
  let mut st := start
  let mut pos := 0
  let mut prev := initial
  let mut total : Term ← `((rfl : ColorWorkReplay.run (fastStep $layout) 0 $initial = some $initial))
  let mut cache : ColorWorkSnapshot.Cache := {}
  while pos < count do
    let mut n := 0
    let label := Name.str `states s!"s{pos}"
    let proof := Name.str `steps s!"s{pos}"
    let mut curr : Term := ref label
    let mut proven : Term := ref proof
    let (ms, _) := ColorWorkRejectCertificate.streak e st
    if !ms.isEmpty then
      let rows := ms.take (count-pos)
      let p := rows.foldl ColorWorkReject.push (st.workMoves, st.activeMoves)
      st := ColorWorkReject.assign st p
      n := rows.length
      let (result, h) ← ColorWorkRejectCertificate.verify (name ++ proof) rows p layout prev
      curr := result
      proven := h
    else
      for _ in [:min 8 (count-pos)] do
        if !(ColorWorkRejectCertificate.streak e st).1.isEmpty then break
        let some t := fastStep e st | throwError "unexpected stop at transition {offset+pos+n}"
        st := t
        n := n+1
      cache ← ColorWorkSnapshot.save (ns ++ name) (ns ++ name ++ label) initialExpr st cache
      elabCommand (← `(kernel_run $(id proof) using array_get_eq :
        group ($layout, $(quote n), $prev) = some $curr))
    let joined := Name.str `segments s!"s{pos+n}"
    elabCommand (← `(theorem $(id joined) :
      ColorWorkReplay.run (fastStep $layout) $(quote (pos+n)) $initial = some $curr :=
        ColorWorkReplay.append _ $(quote pos) $(quote n) $initial $prev $curr $total $proven))
    total := ref joined
    pos := pos+n
    prev := curr
  elabCommand (← `(kernel_rfl $(id `endState) : $prev = $target))
  elabCommand (← `(theorem $(mkIdent name) : ColorWorkReplay.run (fastStep $layout) $(quote count) $initial = some $target :=
    Eq.trans $total (congrArg some $(ref `endState))))
  logInfo m!"{name} checked {count} transitions from {offset}"

/-- Join the checked intervals and discharge the production budget and stopping test. -/
def finish (name : Name) (budget : Nat) (layout initial fn graph expected valid initEq : Term)
    (stopped decoded fuelEq : Term) (intervals : List (Nat × Term × Term)) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let ref := fun n => Source.rootIdent (ns ++ name ++ n)
  let id := fun n => mkIdent (name ++ n)
  let mut prev := initial
  let mut total : Term ← `((rfl : ColorWorkReplay.run (fastStep $layout) 0 $initial = some $initial))
  let mut pos := 0
  for (n, curr, proof) in intervals do
    let joined := Name.str `segments s!"s{pos+n}"
    elabCommand (← `(theorem $(id joined) :
      ColorWorkReplay.run (fastStep $layout) $(quote (pos+n)) $initial = some $curr :=
        ColorWorkReplay.append _ $(quote pos) $(quote n) $initial $prev $curr $total $proof))
    total := ref joined
    pos := pos+n
    prev := curr
  if budget ≤ pos then throwError "worklist check needs at least {pos+1} units of fuel"
  let lit := quote budget
  elabCommand (← `(theorem $(id `finished) :
    colorWorklists .empty $fn $lit (State.toState $layout $initial) = .ok (State.toState $layout $prev) :=
      ColorWorkReplay.complete (fastStep $layout) $layout $fn (fastStep_sound $layout $fn $valid)
        $initial $prev $(quote pos) $(quote (budget-pos-1)) $lit rfl $total $stopped))
  elabCommand (← `(theorem $(mkIdent name) :
    let s := initialColoring .empty $fn $graph
    colorWorklists .empty $fn (RefineAllocation.colorFuel $fn s) s = .ok $expected :=
      ColorWorkReplay.transport $fn $layout $initial $prev _ $expected (RefineAllocation.colorFuel $fn) $lit
        $initEq $fuelEq $decoded $(ref `finished)))

end NautyVerified.Build.ColorWorkCertificate
