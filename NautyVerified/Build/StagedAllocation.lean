import NautyVerified.Build.SparseAllocationCertificate
import NautyVerified.Build.ColoringResult
import NautyVerified.Build.SparseWorklistCertificate

/-!
# Allocation certificates split over several modules

For a function too large to certify in one module, `prepare_allocation for f from p`
(`p` is `dense` or `sparse`) publishes the input and the native allocation trace in the
current namespace. Separate modules, each importing it, then prove one checkpoint each
with `allocation_stage <stage> for f from p`, where `<stage>` is `built`, `cleaned`,
`validator`, `round<k>.prepared` (k ≥ 2) or `round<k>.colored`. A large round's colouring
can instead be split (`colorPart`): `round<k>.data`, `.liveness`, `.interference`, `.worklist` (or, cutting the worklist into
`shards` intervals, `.start`, `.bounds`, `.to<i>`, `.endpoint` and `.work`; each interval
boundary costs minutes, so this only pays for very long runs), `.assign` and finally
`.join`, which proves `stage.round<k>.colored`. The checkpoint is
`stage.<stage>`, proved by the same generator the one-module certificate uses. A last
module imports them all and runs `certify_allocation from_prepared f from p`, which checks
the remaining cheap stages and composes the proof, exactly as `certify_sparse_allocation
from_prepared` does.
-/

namespace NautyVerified.Build.StagedAllocation

open Lean Elab Command CompCert4Lean Backend Allocator SparseAllocationCertificate

private def source (p : Ident) (fn : Ident) : CommandElabM InputSource :=
  match p.getId with
  | `dense => snapshotSource `NautyVerified.Build.denseSnap.global fn
  | `sparse => snapshotSource sparseSnapshots fn
  | _ => throwErrorAt p "expected `dense` or `sparse`"

private def here : CommandElabM Output := return ⟨.anonymous, ← getCurrNamespace⟩

elab "prepare_allocation " "for " fn:ident " from " p:ident : command => do
  let src ← source p fn
  let i ← readInputFrom src fn
  let o ← here
  saveInputFor src o fn i
  saveTrace o (← checked "allocation rounds" (traceRounds i))

/-- The cumulative spill requests entering round `r` (0-based), as a term over the saved
`round<j>.needed`, matching `verifyRounds`'s `round<j>.requested` by unfolding. -/
private def requested (o : Output) (r : Nat) : CommandElabM Term := do
  let mut t ← `(({} : IndexSet))
  for j in [0:r] do
    t ← `(setUnion $t $((o.round j).ref `needed))
  return t

private def roundOf (s : String) : Option Nat :=
  if s.startsWith "round" then (s.drop 5).toNat? |>.map (· - 1) else none


private theorem color_eq (f : XFunction) (l : Liveness) (g : Interference)
    (s : ColoringState) (c : Coloring) (hl : analyzeLiveness f = .ok l)
    (hg : buildInterference config f l = g)
    (hw : let i := initialColoring .empty f g
          colorWorklists .empty f (RefineAllocation.colorFuel f i) i = .ok s)
    (ha : assignColors .empty f s = .ok c) : AllocationRounds.color f = .ok c :=
  SparseColorCertificate.color_of_liveness _ _ _ hl
    (RefineAllocation.coloring_of_passes _ _ _ _ _ hg hw ha)

private def transitions (e : ColorWorkState.Layout) (s : ColorWorkState.State) (budget : Nat) :
    Except String Nat := do
  let mut current := s
  for n in [:budget] do
    let some next := ColorWorkState.fastStep e current | return n
    current := next
  throw "coloring worklist did not stop within the production fuel"

private def evalConst (α : Type) (n : Name) : CommandElabM α := do
  let ty ← liftCoreM <| return (← getConstInfo n).type
  liftTermElabM <| unsafe Meta.evalExpr α ty (mkConst n)

/-- One part of round `r`'s colouring of `f` (the function term `fn`), with the worklist
replay cut into `shards` intervals. The parts' declarations live under
`stage.round<r+1>.<part>`; `data` holds the native liveness, graph and final state. -/
def colorPart (o : Output) (r : Nat) (part : String) (shards : Nat) (f : XFunction)
    (fn colors : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let base : Name := `stage ++ Name.mkSimple s!"round{r+1}"
  let ref (k : Name) := Source.rootIdent (ns ++ base ++ k)
  let data := base ++ `data
  let l := ref (`data ++ `live)
  let g := ref (`data ++ `graph)
  let terminal := ref (`data ++ `terminal)
  let so : Output := ⟨base ++ `start, ns⟩
  let plan (n : Nat) : ColorWorkShards.Plan :=
    let stops := ((List.range shards).map fun i => n * (i + 1) / shards).eraseDups
    .named (base ++ `bounds) s!"round{r+1}To" stops
  -- The native replay inputs, from the `start` part's declarations.
  let replay : CommandElabM (ColorWorkState.Layout × ColorWorkState.State × Nat × Nat) := do
    let e ← evalConst ColorWorkState.Layout (ns ++ so.path ++ `layout)
    let s ← evalConst ColorWorkState.State (ns ++ so.path ++ `start)
    let budget := RefineAllocation.colorFuel f (s.toState e)
    let .ok n := transitions e s budget | throwError "coloring worklist exhausted its fuel"
    return (e, s, budget, n)
  let lt := so.ref `layout
  let st := so.ref `start
  match part with
  | "data" =>
    let .ok live := analyzeLiveness f | throwError "liveness failed"
    let graph := buildInterference config f live
    Source.addDef (ns ++ data ++ `live) (toTypeExpr Liveness) (toExpr live)
    Source.addDef (ns ++ data ++ `graph) (toTypeExpr Interference) (toExpr graph)
    let i := initialColoring .empty f graph
    let .ok s := colorWorklists .empty f (RefineAllocation.colorFuel f i) i
      | throwError "coloring exhausted its fuel"
    Source.addDef (ns ++ data ++ `terminal) (toTypeExpr ColoringState) (toExpr s)
  | "liveness" => LiveCertificate.verify (base ++ `liveness) f fn l
  | "interference" =>
    let .ok live := analyzeLiveness f | throwError "liveness failed"
    GraphCertificate.verify (base ++ `interference) config f live (← `(config)) fn l g
  | "start" =>
    let .ok live := analyzeLiveness f | throwError "liveness failed"
    discard <| SparseColorStart.verify so f (buildInterference config f live) fn g
  | "worklist" =>
    let .ok live := analyzeLiveness f | throwError "liveness failed"
    let init ← SparseColorStart.verify so f (buildInterference config f live) fn g
    SparseWorklistCertificate.verify (base ++ `workEq) f init fn g terminal
  | "bounds" =>
    let (e, s, _, n) ← replay
    (plan n).saveBounds e s st
  | "endpoint" =>
    let (_, _, budget, n) ← replay
    (plan n).endpoint (base ++ `end) budget lt st fn terminal
  | "work" =>
    let (_, _, budget, n) ← replay
    (plan n).finish (base ++ `workEq) budget lt st fn g terminal (so.ref `valid) (so.ref `start_eq)
      (base ++ `end)
  | "assign" =>
    let s ← evalConst ColoringState (ns ++ data ++ `terminal)
    if s.stack.isEmpty then
      elabCommand (← `(def $(mkIdent (base ++ `assign)) (p : XFunction × ColoringState) :=
        assignColors .empty p.1 p.2))
      elabCommand (← `(kernel_run $(mkIdent (base ++ `assignEq)) using array_get_eq, array_fold_eq,
        array_for_eq : $(ref `assign) ($fn,$terminal) = .ok $colors))
    else
      AssignCertificate.verify (base ++ `assignEq) f s fn terminal colors
  | "join" =>
    elabCommand (← `(theorem $(mkIdent (base ++ `colored)) : AllocationRounds.color $fn = .ok $colors :=
      color_eq _ _ _ _ _ $(ref `liveness) $(ref `interference) $(ref `workEq) $(ref `assignEq)))
  | _ =>
    let some i := (part.drop 2).toNat? | throwError "unknown colouring part {part}"
    unless part.startsWith "to" do throwError "unknown colouring part {part}"
    let (e, s, _, n) ← replay
    let some (stop, _) := (plan n).ends[i - 1]? | throwError "no worklist shard {i}"
    (plan n).checkTo stop e s lt st

elab "allocation_stage " stage:ident " for " fn:ident " from " p:ident : command => do
  let src ← source p fn
  let i ← readInputFrom src fn
  let t ← checked "allocation rounds" (traceRounds i)
  let o ← here
  let out : Output := {o with path := `stage ++ stage.getId}
  match stage.getId with
  | `built => SparseRangeCertificate.verify out.path i.rtl i.types (o.ref `rtl) (o.ref `types) (o.ref `xtl)
  | `cleaned => SparseCleanCertificate.verify out t.xtl (o.ref `xtl) (o.ref `trimmed) (o.ref `deadCount)
  | `validator => verifyValidator o i
  | .str (.str .anonymous rs) k =>
    let some r := roundOf rs | throwErrorAt stage "unknown stage"
    let some round := t.rounds[r]? | throwErrorAt stage "the allocation has {t.rounds.size} rounds"
    let fn := if r == 0 then o.ref `trimmed else (o.round r).ref `function
    match k with
    | "prepared" =>
      if r == 0 then throwErrorAt stage "round1.prepared is checked by the final module"
      let reqs := (t.rounds.extract 0 r).foldl (fun acc x => setUnion acc x.needed) {}
      SparseInsertionCertificate.verify out t.trimmed reqs r (o.ref `trimmed) fn (← requested o r)
    | "colored" => SparseColorCertificate.verify out.path round.function fn ((o.round r).ref `colors)
    | _ => throwErrorAt stage "unknown stage"
  | .str (.str (.str .anonymous rs) k) shards =>
    let some r := roundOf rs | throwErrorAt stage "unknown stage"
    let some round := t.rounds[r]? | throwErrorAt stage "the allocation has {t.rounds.size} rounds"
    let fn := if r == 0 then o.ref `trimmed else (o.round r).ref `function
    let some p := shards.drop 6 |>.toNat? | throwErrorAt stage "expected `shards<P>`"
    colorPart o r k p round.function fn ((o.round r).ref `colors)
  | _ => throwErrorAt stage "unknown stage"

/-- The checkpoints that `allocation_stage` proves for this function. -/
def stages (rounds : Nat) : List Name :=
  [`built, `cleaned] ++ (List.range rounds).flatMap fun r =>
    let n := Name.mkSimple s!"round{r+1}"
    (if r == 0 then [] else [n ++ `prepared]) ++ [n ++ `colored]

elab "certify_allocation " "from_prepared " fn:ident " from " p:ident : command => do
  let src ← source p fn
  let i ← readInputFrom src fn
  let t ← checked "allocation rounds" (traceRounds i)
  let ns ← getCurrNamespace
  let mut hints : NameMap Term := {}
  for k in stages t.rounds.size do
    hints := hints.insert k (Source.rootIdent (ns ++ `stage ++ k))
  verifyPrepared src fn hints (p.getId == `sparse)

end NautyVerified.Build.StagedAllocation
