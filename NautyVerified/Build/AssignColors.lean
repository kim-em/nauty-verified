import NautyVerified.Build.FoldRun
import CompCert4Lean.Allocator.Coloring

namespace NautyVerified.Build.AssignColors

open Lean Meta Elab Command CompCert4Lean Allocator Backend.Locations

abbrev Slots := Array (Option loc) × Array Nat

def initial (f : XFunction) : Slots := (f.variables.map Variable.fixed, #[0, 0])

theorem initial_size (f : XFunction) : (initial f).1.size = f.variables.size := by
  simp [initial]

-- Extract both for-loop bodies directly from the production definition. The theorem
-- below checks definitionally that they reconstruct the entire allocator phase.
private partial def loopOfBind (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.headBeta
  if let .letE _ _ v body _ := e then return ← loopOfBind (body.instantiate1 v)
  unless e.isAppOf ``Bind.bind do throwError "expected bind, found {e.getAppFn}"
  let args := e.getAppArgs
  let loop := args[args.size-2]!
  unless loop.isAppOf ``ForIn.forIn do throwError "expected forIn, found {loop.getAppFn}"
  return (loop.getAppArgs.back!, args.back!)

private def saveLoop (nm : Name) (args : Array Expr) (e : Expr) : MetaM Unit := do
  let value ← mkLambdaFVars args e
  let type ← inferType value
  addAndCompile <| .defnDecl { name := nm, levelParams := [], type, value, hints := .regular 1, safety := .safe }

run_cmd
  let ns ← getCurrNamespace
  let .defnInfo d ← getConstInfo ``assignColors | throwError "missing assignColors"
  liftTermElabM <| lambdaTelescope d.value fun args body => do
    let (choose, cont) ← loopOfBind body
    saveLoop (ns ++ `pick) args choose
    lambdaTelescope cont fun result inner => do
      let (collect, _) ← loopOfBind inner
      saveLoop (ns ++ `collect) (args ++ result) collect

def step {σ : Type} (f : Nat → σ → Except String (ForInStep σ)) (s : σ) (i : Nat) : Except String σ := do
  match ← f i s with
  | .yield v => return v
  | .done _ => throw "unexpected early exit from color assignment"

private theorem for_of_fold {σ : Type} (f : Nat → σ → Except String (ForInStep σ)) (xs : List Nat)
    (a b : σ) (h : xs.foldlM (step f) a = .ok b) : forIn xs a f = .ok b := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldlM_cons] at h
    rw [List.forIn_cons]
    cases he : f x a with
    | error e => simp [step, he, bind, Except.bind] at h
    | ok v =>
      cases v with
      | done v => simp [step, he, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | yield v =>
        simp [step, he, bind, Except.bind, pure, Except.pure] at h ⊢
        exact ih _ h

def indices (f : XFunction) := List.range f.variables.size

theorem of_loops (c : AllocationContext) (f : XFunction) (s : ColoringState) (middle : Slots)
    (out : Coloring) (hp : s.stack.foldlM (step (pick c f s)) (initial f) = .ok middle)
    (hc : (indices f).foldlM (step (collect c f s middle)) #[] = .ok out.locations)
    (hn : s.coalesced = out.coalesced) : assignColors c f s = .ok out := by
  have p := for_of_fold _ _ _ _ hp
  have h := for_of_fold _ _ _ _ hc
  have q : forIn [:f.variables.size] (#[] : Array loc) (collect c f s middle) = .ok out.locations := by
    simpa [Std.Legacy.Range.forIn_eq_forIn_range', indices, Std.Legacy.Range.size, List.range_eq_range'] using h
  change (do let colors ← forIn s.stack (initial f) (pick c f s)
             let locations ← forIn [:f.variables.size] (#[] : Array loc) (collect c f s colors)
             return ({locations, coalesced := s.coalesced} : Coloring)) = _
  rw [p]
  change (do let locations ← forIn [:f.variables.size] (#[] : Array loc) (collect c f s middle)
             return ({locations, coalesced := s.coalesced} : Coloring)) = _
  rw [q, hn]
  rfl

end NautyVerified.Build.AssignColors
