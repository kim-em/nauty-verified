import NautyVerified.Build.AllocationCertificateData
import NautyVerified.Build.AllocationRounds

/-! The witnesses proposed for a register-allocation certificate. -/
namespace NautyVerified.Build.SparseAllocationCertificate

open Lean Elab Command CompCert4Lean Backend Allocator Common.AST Lib.Maps

structure Output where
  path : Name
  root : Name

def Output.id (o : Output) (k : Name) := mkIdent (o.path ++ k)
def Output.ref (o : Output) (k : Name) := Source.rootIdent (o.root ++ o.path ++ k)
def Output.save (o : Output) {α : Type} [ToExpr α] (k : Name) (v : α) : CommandElabM Unit :=
  Source.addDef (o.root ++ o.path ++ k) (toTypeExpr α) (toExpr v)
def Output.round (o : Output) (r : Nat) : Output := {o with path := o.path ++ .str .anonymous s!"round{r+1}"}

def checked {α : Type} (label : String) : Except String α → CommandElabM α
  | .ok a => pure a
  | .error e => throwError "{label}: {e}"

private def typeMap (f : RTL.function) : Common.Errors.res (PTree.tree typ) := do
  let e ← RTLtyping.type_code config f RTLtyping.S.initial
  let e ← RTLtyping.S.set_list e f.fn_params (proj_sig_args f.fn_sig)
  let e ← Common.Unityping.UniSolver.solve_constraints RTLtyping.RTLtypes.algebra e
  return e.te_typ

structure Input where
  rtl : RTL.function
  table : PTree.tree typ
  allocated : LTL.function

def Input.types (i : Input) : RTLtyping.regenv := fun r => (PTree.get r i.table).getD .Tint

structure InputSource where
  program : RTL.program
  lookup : ident → Name
  globals : Name

/-- The input for certifying `name` of a program, read from its snapshot
`<globals>.<name>` (see `RTLSnapshot`) rather than from the whole retained program,
so the certificate's module depends on this one function only. -/
def snapshotSource (globals : Name) (name : Ident) : CommandElabM InputSource := do
  let key := name.getId
  let g ← unsafe liftTermElabM <| Meta.evalExpr (globdef RTL.fundef Unit)
    RTLSnapshot.globalType (mkConst (globals ++ key))
  return ⟨⟨[(.xH, g)], [], .xH⟩, fun _ => key, globals⟩

def sparseSnapshots : Name := `NautyVerified.Build.sparseSnap.global

def InputSource.global (source : InputSource) (name : Ident) : Ident :=
  Source.rootIdent (source.globals ++ name.getId)

def readInputFrom (source : InputSource) (name : Ident) : CommandElabM Input := do
  let key := name.getId
  let some (_, .Gfun (.Internal f)) := source.program.prog_defs.find? (fun p => source.lookup p.1 == key)
    | throwErrorAt name "expected the name of an internal function under {source.globals}"
  let .OK table := typeMap f | throwErrorAt name "type inference failed on {key}"
  let (a,_) ← checked s!"production allocation of {key}" (allocate config .empty f)
  return ⟨f, table, a⟩

def readInput (name : Ident) : CommandElabM Input := do
  readInputFrom (← snapshotSource sparseSnapshots name) name

def typeFunction := RTLtyping.type_function config

def saveInputFor (source : InputSource) (o : Output) (name : Ident) (i : Input) : CommandElabM Unit := do
  let global := source.global name
  o.save `rtl i.rtl
  let src := o.ref `rtl
  elabCommand (← `(kernel_rfl $(o.id `rtl_eq) : $global = .Gfun (.Internal $src)))
  o.save `allocated i.allocated
  o.save `typeMap i.table
  elabCommand (← `(def $(o.id `types) : RTLtyping.regenv := fun r => (PTree.get r $(o.ref `typeMap)).getD .Tint))
  elabCommand (← `(kernel_run $(o.id `types_eq) : typeFunction $src = .OK $(o.ref `types)))

def saveInput (o : Output) (name : Ident) (i : Input) : CommandElabM Unit := do
  saveInputFor (← snapshotSource sparseSnapshots name) o name i

structure Round where
  function : XFunction
  reused : Nat
  colors : Coloring
  needed : IndexSet

structure Trace where
  xtl : XFunction
  trimmed : XFunction
  dead : Nat
  rounds : Array Round
  removed : Nat
  words : Nat

/-- Follow the production spill requests to obtain concrete intermediate witnesses. -/
def traceRounds (i : Input) : Except String Trace := do
  let x ← buildXTL config i.rtl i.types
  let (original,dead) ← AllocationRounds.clean x
  let mut rounds := #[]
  let mut requests : IndexSet := {}
  for r in [:40] do
    let (f,reused) ← AllocationRounds.prepare original requests r
    let colors ← AllocationRounds.color f
    let needed ← neededSpills f colors
    rounds := rounds.push ⟨f, reused, colors, needed⟩
    if needed.isEmpty then
      let (_,removed,words) ← emitLTL f colors
      return ⟨x, original, dead, rounds, removed, words⟩
    requests := setUnion requests needed
  throw "allocation exhausted its 40 rounds"

def saveTrace (o : Output) (t : Trace) : CommandElabM Unit := do
  o.save `xtl t.xtl
  o.save `trimmed t.trimmed
  o.save `deadCount t.dead
  o.save `removedMoves t.removed
  o.save `stackWords t.words
  for (round,r) in t.rounds.zipIdx do
    let stage := o.round r
    if r != 0 then stage.save `function round.function
    stage.save `colors round.colors
    unless round.needed.isEmpty do stage.save `needed round.needed

/-- Publish this function's witnesses before checking its stages in separate Lean modules. -/
elab "prepare_sparse_allocation " "for " fn:ident : command => do
  let o : Output := ⟨.anonymous, ← getCurrNamespace⟩
  let i ← readInput fn
  saveInput o fn i
  saveTrace o (← checked "allocation rounds" (traceRounds i))

end NautyVerified.Build.SparseAllocationCertificate
