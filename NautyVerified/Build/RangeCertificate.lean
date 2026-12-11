import NautyVerified.Build.RangeTrace
import NautyVerified.Build.AllocationCertificateData

namespace NautyVerified.Build.RangeCertificate

open Lean Elab Command CompCert4Lean Allocator RangeTrace

private structure Dictionary where
  maps : Array IndexMap := #[]
  keys : Std.HashMap Expr Nat := {}

private def intern (m : IndexMap) (d : Dictionary) : Nat × Dictionary :=
  let key := toExpr m
  match d.keys[key]? with
  | some i => (i,d)
  | none => (d.maps.size, ⟨d.maps.push m, d.keys.insert key d.maps.size⟩)

private structure Trace where
  maps : Array IndexMap
  blocks : Array RangeInfo
  first : RangeTrace.State
  rows : Array Row
  last : RangeTrace.State

private def propose (initial : AllocationRanges.Work) (fuel : Nat) : Except String Trace := do
  let es := initial.ranges.entries
  let ps := initial.ranges.parents
  let blocks := es.map fun b => { b with before := {}, after := {} }
  let (_, empty) := intern {} {}
  let mut d := empty
  let mut pre : IndexMap := {}
  let mut post : IndexMap := {}
  for i in [:es.size] do
    let b := es[i]?.getD {}
    let (k,next) := intern b.before d
    let (l,next) := intern b.after next
    d := next
    if k != 0 then pre := pre.insert i k
    if l != 0 then post := post.insert i l
  let mut links : IndexMap := {}
  for i in [:ps.size] do
    if ps[i]! != i then links := links.insert i ps[i]!
  let start : RangeTrace.State := ⟨initial.pending, initial.queued, pre, post, links⟩
  let mut w := start
  let mut rows := #[]
  for _ in [:fuel] do
    let i :: rest := w.pending | return ⟨d.maps,blocks,start,rows,w⟩
    let c : RangeTrace.Context := ⟨es.size, ps.size, fun j => blocks[j]?.getD {}, fun j => d.maps[j]?.getD {}⟩
    let b := entry c w.before w.after i
    let ins := b.successors.map (atId c.n w.before)
    let changes := RangePlan.describe b (ins.map c.dict)
    let (k,next) := intern changes.before d
    let (l,next) := intern changes.after next
    d := next
    let r : Row := ⟨i, atId c.n w.before i, atId c.n w.after i, ins, k, l, changes.pairs,
      changes.before.size != b.before.size⟩
    w := advance c r rest w
    rows := rows.push r
  throw "exhausted the live-range splitter budget"

private def save {α : Type} [ToExpr α] (nm : Name) (v : α) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl {
    name := nm, levelParams := [], type := toTypeExpr α, value := toExpr v, hints := .abbrev, safety := .safe }

private def table {α : Type} [ToExpr α] (nm : Name) (xs : Array α) : CommandElabM Unit := do
  if h : 0 < xs.size then
    let t := RArray.ofArray xs h
    let value ← liftTermElabM <| t.toExpr (toTypeExpr α) toExpr
    liftCoreM <| addDecl <| .defnDecl {
      name := nm, levelParams := [], type := mkApp (mkConst ``RArray [0]) (toTypeExpr α),
      value, hints := .abbrev, safety := .safe }
  else throwError "empty lookup table"

/-- Reify the proposed maps and control checkpoints, then check each group by kernel conversion. -/
def verify (name : Name) (initial : AllocationRanges.Work) (fuel : Nat)
    (initialTerm vars fuelTerm result : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun (n : Name) => mkIdent (name ++ n)
  let ref := fun (n : Name) => Source.rootIdent (ns ++ name ++ n)
  let .ok t := propose initial fuel | throwError "failed to propose live-range trace"
  let n := initial.ranges.entries.size
  let m := initial.ranges.parents.size
  table (ns ++ name ++ `blocks) t.blocks
  table (ns ++ name ++ `maps) t.maps
  save (ns ++ name ++ `first) t.first
  save (ns ++ name ++ `last) t.last
  let c := ref `context
  let first := ref `first
  let last := ref `last
  let validGroup := ref `validGroup
  let replayGroup := ref `replayGroup
  let hz := ref `empty_eq
  let context : RangeTrace.Context := ⟨n, m, fun i => t.blocks[i]?.getD {}, fun i => t.maps[i]?.getD {}⟩
  elabCommand (← `(noncomputable def $(id `context) : RangeTrace.Context := ⟨$(quote n), $(quote m),
    RArray.getImpl $(ref `blocks), RArray.getImpl $(ref `maps)⟩))
  elabCommand (← `(kernel_rfl $(id `empty_eq) : ($c).dict 0 = {}))
  elabCommand (← `(noncomputable def $(id `restore) := restored $c $vars))
  elabCommand (← `(kernel_rfl $(id `start_restored) : $(ref `restore) $first = $initialTerm))
  elabCommand (← `(theorem $(id `start_eq) : decode $c $vars $first = $initialTerm :=
    (decode_eq ..).trans $(ref `start_restored)))
  elabCommand (← `(noncomputable def $(id `endRanges) (w : RangeTrace.State) := ($(ref `restore) w).ranges))
  elabCommand (← `(kernel_rfl $(id `end_eq) : $(ref `endRanges) $last = $result))
  elabCommand (← `(noncomputable def $(id `validGroup) (xs : List Row) := xs.all (valid $c)))
  elabCommand (← `(noncomputable def $(id `replayGroup) (arg : List Row × RangeTrace.State) := arg.1.foldlM (consume $c) arg.2))
  let mut w := t.first
  let mut wTerm := first
  let mut i := 0
  let mut eqns : Array Term := #[]
  while i < t.rows.size do
    let xs := (t.rows.extract i (i + 128)).toList
    let some next := xs.foldlM (consume context) w | throwError "invalid trace at step {i}"
    let j := i + xs.length
    let group := .str `groups s!"r{i}"
    let v := .str `groups s!"v{i}"
    let e := .str `groups s!"e{i}"
    let link := .str `groups s!"l{i}"
    let label := .str `states s!"s{j}"
    let tTerm ← if j == t.rows.size then pure last else do
      save (ns ++ name ++ label) next
      pure (ref label)
    save (ns ++ name ++ group) xs
    let rows := ref group
    elabCommand (← `(kernel_rfl $(id v) : $validGroup $rows = true))
    elabCommand (← `(kernel_rfl $(id e) : $replayGroup ($rows,$wTerm) = some $tTerm))
    elabCommand (← `(theorem $(id link) :
      AllocationRanges.run $(quote (fuel-i)) (decode $c $vars $wTerm) =
        AllocationRanges.run $(quote (fuel-j)) (decode $c $vars $tTerm) :=
      resume $c $vars $hz $rows $wTerm $tTerm $(quote (fuel-j)) (by decide) $(ref v) $(ref e)))
    eqns := eqns.push (ref link)
    i := j
    wTerm := tTerm
    w := next
  let mut tail : Term ← `(end_run $c $vars $last $result $(quote (fuel-i-1)) rfl $(ref `end_eq))
  for eqn in eqns.toList.reverse do
    tail ← `(Eq.trans $eqn $tail)
  elabCommand (← `(theorem $(mkIdent name) : AllocationRanges.run $fuelTerm $initialTerm = .ok $result :=
    (congrArg (AllocationRanges.run $fuelTerm) $(ref `start_eq).symm).trans $tail))
  logInfo m!"checked {i} range worklist steps and {t.maps.size} distinct maps"

end NautyVerified.Build.RangeCertificate
