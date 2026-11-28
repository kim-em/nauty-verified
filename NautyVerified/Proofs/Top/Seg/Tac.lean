import NautyVerified.Proofs.Top.Seg.Bundles

/-!
# Side goals of `nauty()`'s segments

The frame side goals of the segments are disequalities of blocks, list
memberships, validity of a block in a later memory, and frames composed along
a chain of steps. `tgn` normalises a goal (`¬ (A ∨ B)`, `z ∉ L`, `∧`) and
closes each part with the one closer its shape calls for:

- `top_ne` for `a ≠ b`: it classifies both sides as a block of the
  `NautyEnv` (`E.x`), an entry of `topNew` (the caller's blocks, the
  workspace, `initstatus`, the nine allocations; from the `TopBlocks`
  hypothesis in context), an external block (`TopArgs.ext`), or `D`'s
  workspace pair, and applies the lemma for that pair of classes;
- `top_mem` for `x ∈ L` with `x` an entry of the literal `L`;
- `top_valid` for `Mem.valid_block m z`: a path of validity-growth
  hypotheses `∀ z, valid A z → valid B z` from a memory where `z` is valid by
  assumption, by `TopCtx` (globals and external blocks in `m₀`, the caller's
  blocks in `mE`);
- `top_fresh` for `¬ Mem.valid_block m z` with `z` an entry of `topNew`;
- `top_unch` for `Unch A C W`: a path of `Unch` hypotheses from `A` to `C`,
  composed with `Unch.trans_or`, leaving the inclusion of the frames.
-/

namespace NautyVerified.Proofs.Top

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open NautyVerified NautyVerified.Logic NautyVerified.Program
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Dispatch (Ops DispatchRep DispatchC)
open Hex.GraphIso.Nauty

/-- Two steps compose, their frames joined. -/
theorem Unch.trans_or {m₁ m₂ m₃ : mem} {S T : block → Prop} (h₁ : Unch m₁ m₂ S)
    (h₂ : Unch m₂ m₃ T) : Unch m₁ m₃ (fun z => S z ∨ T z) :=
  (h₁.mono fun _ h => .inl h).trans (h₂.mono fun _ h => .inr h)

/-- A block not valid in `m` differs from one valid there. -/
theorem ne_of_valid' {m : mem} {a b : block} (ha : ¬ Mem.valid_block m a)
    (hb : Mem.valid_block m b) : a ≠ b := fun h => ha (h ▸ hb)

section Generic

variable {ge : genv} [E : NautyEnv ge] {O : Ops} {n : Nat}

theorem env_wsP' {D : DispatchC ge O} {z : block} (hz : z ∈ E.blocks) : z ≠ D.wsP :=
  fun h => D.globs_env _ D.wsP_mem (h ▸ hz)

theorem env_wsS' {D : DispatchC ge O} {z : block} (hz : z ∈ E.blocks) : z ≠ D.wsS :=
  fun h => D.globs_env _ D.wsS_mem (h ▸ hz)

theorem env_globs' {D : DispatchC ge O} {z : block} (hz : z ∈ E.blocks) : z ∉ D.globs :=
  fun h => D.globs_env _ h hz

theorem env_wglobs' {D : DispatchC ge O} {z : block} (hz : z ∈ E.blocks) : z ∉ D.wglobs :=
  fun h => D.globs_env _ (D.wglobs_sub _ h) hz

variable [T : TopEnv ge]
variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]
variable {I : TopIn ge O n} {m₀ mE m1 : mem} {bI : block} {cb : Nat → Nat × block}

theorem TopCtx.ext_env (hC : TopCtx I m₀ mE m1 bI) {x z : block} (hx : x ∈ I.a.ext)
    (hz : z ∈ E.blocks) : x ≠ z := fun h => (hC.init.extEnv x hx).1 (h ▸ hz)

theorem TopCtx.ext_globs (hC : TopCtx I m₀ mE m1 bI) {x : block} (hx : x ∈ I.a.ext) :
    x ∉ I.D.globs := (hC.init.extEnv x hx).2

theorem TopCtx.ext_wsP (hC : TopCtx I m₀ mE m1 bI) {x : block} (hx : x ∈ I.a.ext) :
    x ≠ I.D.wsP := fun h => hC.ext_globs hx (h ▸ I.D.wsP_mem)

theorem TopCtx.ext_wsS (hC : TopCtx I m₀ mE m1 bI) {x : block} (hx : x ∈ I.a.ext) :
    x ≠ I.D.wsS := fun h => hC.ext_globs hx (h ▸ I.D.wsS_mem)

theorem TopBlocks.ne_env (hB : TopBlocks I m₀ m1 bI cb) (hC : TopCtx I m₀ mE m1 bI) {x z : block}
    (hx : x ∈ topNew I bI cb) (hz : z ∈ E.blocks) : x ≠ z :=
  ne_of_valid' (hB.fresh x hx) (hC.init.envValid z hz)

theorem TopBlocks.ne_ext (hB : TopBlocks I m₀ m1 bI cb) (hC : TopCtx I m₀ mE m1 bI) {x y : block}
    (hx : x ∈ topNew I bI cb) (hy : y ∈ I.a.ext) : x ≠ y :=
  ne_of_valid' (hB.fresh x hx) (hC.init.extValid y hy)

theorem TopBlocks.notin_globs (hB : TopBlocks I m₀ m1 bI cb) (hC : TopCtx I m₀ mE m1 bI)
    {x : block} (hx : x ∈ topNew I bI cb) : x ∉ I.D.globs :=
  fun h => hB.fresh x hx (hC.init.globsValid x h)

theorem TopBlocks.notin_wglobs (hB : TopBlocks I m₀ m1 bI cb) (hC : TopCtx I m₀ mE m1 bI)
    {x : block} (hx : x ∈ topNew I bI cb) : x ∉ I.D.wglobs :=
  fun h => hB.notin_globs hC hx (I.D.wglobs_sub _ h)

theorem TopBlocks.ne_wsP (hB : TopBlocks I m₀ m1 bI cb) (hC : TopCtx I m₀ mE m1 bI) {x : block}
    (hx : x ∈ topNew I bI cb) : x ≠ I.D.wsP := fun h => hB.notin_globs hC hx (h ▸ I.D.wsP_mem)

theorem TopBlocks.ne_wsS (hB : TopBlocks I m₀ m1 bI cb) (hC : TopCtx I m₀ mE m1 bI) {x : block}
    (hx : x ∈ topNew I bI cb) : x ≠ I.D.wsS := fun h => hB.notin_globs hC hx (h ▸ I.D.wsS_mem)

theorem TopBlocks.ne_fn (hB : TopBlocks I m₀ m1 bI cb) (hC : TopCtx I m₀ mE m1 bI) {x b : block}
    (hx : x ∈ topNew I bI cb) (hb : b ∈ fnsG I.D.toDispatchRep I.a.bout I.a.bua) : x ≠ b :=
  ne_of_valid' (hB.fresh x hx) (Mem.perm_valid_block _ _ _ _ _ (hC.init.fns b hb).perm)

end Generic

open Lean Meta Elab Tactic

/-- The two sides of a disequality goal `a ≠ b` or `¬ a = b`. -/
def neSides (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← instantiateMVars ty
  if let some (_, a, b) := ty.app3? ``Ne then return some (a, b)
  if let some p := ty.not? then
    if let some (_, a, b) := (← whnfR p).eq? then return some (a, b)
  return none

/-- The index of `x` among the entries of the list literal `l`. -/
def entryIdx (l x : Expr) : MetaM (Option Nat) := do
  let es ← Search.listEntries l
  for i in [0:es.size] do
    if ← withReducibleAndInstances (isDefEq es[i]! x) then return some i
  return none

/-- `List.Mem` of entry `i`, as syntax. -/
def memStx (i : Nat) : TermElabM Term := do
  let mut stx ← `(List.Mem.head _)
  for _ in [0:i] do
    stx ← `(List.Mem.tail _ $stx)
  return stx

/-- A local hypothesis whose type is an application of `c`. -/
def findHyp (c : Name) : MetaM (Option Expr) := do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.getAppFn.isConstOf c then return some d.toExpr
  return none

/-- `top_mem`: `x ∈ l` for an entry `x` of the list literal `l`. -/
elab "top_mem" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  let args := ty.getAppArgs
  unless ty.isAppOf ``Membership.mem && args.size == 5 do throwError "top_mem: not a membership"
  let some i ← entryIdx args[3]! args[4]! | throwError "top_mem: not an entry"
  evalTactic (← `(tactic| exact $(← memStx i)))

/-- The classes `top_ne` tells apart. -/
inductive BlkClass where
  | env | new (i : Nat) | ext (i : Nat) | wsP | wsS | other

/-- `top_ne`: `a ≠ b` by the classes of `a` and `b`. -/
elab "top_ne" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (a, b) ← neSides (← goal.getType) | throwError "top_ne: goal is not a disequality"
  let hB? ← findHyp ``TopBlocks
  let hC? ← findHyp ``TopCtx
  let newL? : Option Expr ← match hB? with
    | some hB => do
      let t ← instantiateMVars (← inferType hB)
      let as := t.getAppArgs
      -- `TopBlocks ge E T O n P I m₀ m1 bI cb`
      let I := as[6]!
      let bI := as[9]!
      let cb := as[10]!
      pure (some (← mkAppM ``topNew #[I, bI, cb]))
    | none => pure none
  let extL? : Option Expr ← match hC? with
    | some hC => do
      let t ← instantiateMVars (← inferType hC)
      let I := t.getAppArgs[6]!
      pure (some (← mkAppM ``TopArgs.ext #[← mkAppM ``TopIn.a #[I]]))
    | none => pure none
  let classify (x : Expr) : MetaM BlkClass := do
    let x ← instantiateMVars x
    if let .const nm _ := x.getAppFn then
      if (`NautyVerified.Program.NautyEnv).isPrefixOf nm && x.getAppNumArgs == 2 then
        return .env
      if nm == ``DispatchRep.wsP then return .wsP
      if nm == ``DispatchRep.wsS then return .wsS
    if let some l := newL? then
      if let some i ← entryIdx l x then return .new i
    if let some l := extL? then
      if let some i ← entryIdx l x then return .ext i
    return .other
  let ca ← classify a
  let cb' ← classify b
  let hBs : TermElabM Term := do Term.exprToSyntax hB?.get!
  let hCs : TermElabM Term := do Term.exprToSyntax hC?.get!
  let pwNe (h : Term) (i j : Nat) : TacticM Unit := do
    if i < j then
      evalTactic (← `(tactic| exact NautyVerified.Proofs.Refine.pw_ne $h
        $(Syntax.mkNumLit (toString i)) $(Syntax.mkNumLit (toString j)) (by decide) (by simp)))
    else if j < i then
      evalTactic (← `(tactic| exact Ne.symm (NautyVerified.Proofs.Refine.pw_ne $h
        $(Syntax.mkNumLit (toString j)) $(Syntax.mkNumLit (toString i)) (by decide) (by simp))))
    else throwError "top_ne: both sides are the same entry"
  -- `one` closes `x ≠ y` for the ordered pair of classes; `top_ne` tries both orders.
  let one (c d : BlkClass) (symm : Bool) : TacticM Bool := do
    let fin (stx : Term) : TacticM Bool := do
      let stx ← if symm then `(Ne.symm $stx) else pure stx
      evalTactic (← `(tactic| exact $stx))
      return true
    match c, d with
    | .env, .env => evalTactic (← `(tactic| env_ne)); return true
    | .new i, .new j => pwNe (← `(($(← hBs)).pw)) (if symm then j else i) (if symm then i else j)
                        return true
    | .ext i, .ext j => pwNe (← `(($(← hCs)).init.ext)) (if symm then j else i)
                          (if symm then i else j)
                        return true
    | .new i, .env => fin (← `(TopBlocks.ne_env $(← hBs) $(← hCs) $(← memStx i) (by top_mem)))
    | .new i, .ext j => fin (← `(TopBlocks.ne_ext $(← hBs) $(← hCs) $(← memStx i) $(← memStx j)))
    | .new i, .wsP => fin (← `(TopBlocks.ne_wsP $(← hBs) $(← hCs) $(← memStx i)))
    | .new i, .wsS => fin (← `(TopBlocks.ne_wsS $(← hBs) $(← hCs) $(← memStx i)))
    | .ext i, .env => fin (← `(TopCtx.ext_env $(← hCs) $(← memStx i) (by top_mem)))
    | .ext i, .wsP => fin (← `(TopCtx.ext_wsP $(← hCs) $(← memStx i)))
    | .ext i, .wsS => fin (← `(TopCtx.ext_wsS $(← hCs) $(← memStx i)))
    | .env, .wsP => fin (← `(env_wsP' (by top_mem)))
    | .env, .wsS => fin (← `(env_wsS' (by top_mem)))
    | _, _ => return false
  if ← one ca cb' false then return
  -- the swapped pair: close `b ≠ a` and flip
  match ca, cb' with
  | .env, .env | .new _, .new _ | .ext _, .ext _ => throwError "top_ne: unreachable"
  | _, _ => pure ()
  if ← one cb' ca true then return
  -- no class pair: a hypothesis or its symmetric form
  evalTactic (← `(tactic| first | assumption | exact Ne.symm ‹_›))

/-- `top_fresh`: `¬ Mem.valid_block m z` for an entry `z` of `topNew`, `m` the
initial memory of the `TopBlocks` hypothesis; or by assumption. -/
elab "top_fresh" : tactic => withMainContext do
  let goal ← getMainGoal
  let some hB ← findHyp ``TopBlocks | evalTactic (← `(tactic| assumption))
  let t ← instantiateMVars (← inferType hB)
  let as := t.getAppArgs
  let l ← mkAppM ``topNew #[as[6]!, as[9]!, as[10]!]
  let ty ← instantiateMVars (← goal.getType)
  let some p := ty.not? | throwError "top_fresh: not a negation"
  let z := p.appArg!
  let some i ← entryIdx l z | evalTactic (← `(tactic| assumption))
  let hBs ← Term.exprToSyntax hB
  evalTactic (← `(tactic| first | assumption | exact ($hBs).fresh _ $(← memStx i)))

/-- The validity-growth hypotheses `∀ z, valid A z → valid B z` in context, as
`(proof, A, B)`, with `TopCtx`'s `grow0` and `g1`. -/
def growEdges : MetaM (Array (Expr × Expr × Expr)) := do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some r ← growOf? d.toExpr t | continue
    out := out.push r
  if let some hC ← findHyp ``TopCtx then
    for f in [``TopCtx.grow0, ``TopCtx.g1] do
      let e ← mkAppM f #[hC]
      if let some r ← growOf? e (← inferType e) then out := out.push r
  return out
where
  growOf? (e t : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
    let .forallE _ _ body _ := t | return none
    let .forallE _ hA hB _ := body | return none
    unless hA.isAppOfArity ``Mem.valid_block 2 && hB.isAppOfArity ``Mem.valid_block 2 do
      return none
    return some (e, hA.appFn!.appArg!, hB.appFn!.appArg!)

/-- `top_valid`: `Mem.valid_block m z` along validity-growth hypotheses. -/
elab "top_valid" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``Mem.valid_block 2 do throwError "top_valid: not a validity goal"
  let m := ty.appFn!.appArg!
  let z := ty.appArg!
  let edges ← growEdges
  let hC? ← findHyp ``TopCtx
  -- base facts: the validity of `z` in `X`, by assumption or `TopCtx`
  let base (X : Expr) : TacticM (Option Expr) := do
    let want ← mkAppM ``Mem.valid_block #[X, z]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if ← withReducible (isDefEq d.type want) then return some d.toExpr
    let some hC := hC? | return none
    let s ← saveState
    let mv ← mkFreshExprMVar want
    let hCs ← Term.exprToSyntax hC
    for stx in [← `(($hCs).init.envValid _ (by top_mem)), ← `(($hCs).init.extValid _ (by top_mem)),
        ← `((($hCs).fresh _ (by top_mem)).2), ← `(($hCs).init.globsValid _ ‹_›)] do
      try
        let e ← Term.elabTermEnsuringType stx want |>.run'
        Term.synthesizeSyntheticMVarsNoPostponing |>.run'
        let e ← instantiateMVars e
        if !e.hasExprMVar then
          mv.mvarId!.assign e
          return some (← instantiateMVars mv)
      catch _ => s.restore
    return none
  -- depth-first search backwards from `m`
  let rec go (X : Expr) (fuel : Nat) : TacticM (Option Expr) := do
    if let some p ← base X then return some p
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (e, A, B) in edges do
        if ← withReducible (isDefEq B X) then
          if let some p ← go A fuel then
            return some (mkApp2 e z p)
      return none
  let some p ← go m 8 | throwError "top_valid: no path to a validity fact for {z}"
  goal.assign p
  replaceMainGoal []

/-- `top_unch`: `Unch A C W` from a path of `Unch` hypotheses from `A` to `C`,
leaving the inclusion of the joined frames in `W` (closed when trivial). -/
elab "top_unch" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``Unch 3 do throwError "top_unch: not an Unch goal"
  let A := ty.getAppArgs[0]!
  let C := ty.getAppArgs[1]!
  let mut hs : Array (Expr × Expr × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Unch 3 then hs := hs.push (d.toExpr, t.getAppArgs[0]!, t.getAppArgs[1]!)
  let rec go (X : Expr) (fuel : Nat) : MetaM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (h, X', Y) in hs do
        if ← withReducible (isDefEq X' X) then
          if ← withReducible (isDefEq Y C) then return some h
          if let some r ← go Y fuel then return some (← mkAppM ``Unch.trans_or #[h, r])
      return none
  let some p ← go A 12 | throwError "top_unch: no path of Unch hypotheses"
  let ps ← Term.exprToSyntax p
  evalTactic (← `(tactic| refine Unch.mono $ps ?_))
  evalTactic (← `(tactic| try exact fun _ h => h))

/-- One normalised side goal, by its shape. -/
elab "top_one" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  if (← neSides ty).isSome then evalTactic (← `(tactic| top_ne)); return
  if ty.isAppOfArity ``Mem.valid_block 2 then evalTactic (← `(tactic| top_valid)); return
  if ty.isAppOf ``Membership.mem then evalTactic (← `(tactic| first | assumption | top_mem)); return
  if ty.isAppOfArity ``Unch 3 then evalTactic (← `(tactic| top_unch)); return
  if let some p := ty.not? then
    if p.isAppOfArity ``Mem.valid_block 2 then evalTactic (← `(tactic| top_fresh)); return
    if p.isAppOf ``Membership.mem then
      -- a block outside an opaque list of `D`
      evalTactic (← `(tactic|
        first
          | assumption
          | exact TopBlocks.notin_wglobs ‹_› ‹_› (by top_mem)
          | exact TopBlocks.notin_globs ‹_› ‹_› (by top_mem)
          | exact env_wglobs' (by top_mem)
          | exact env_globs' (by top_mem)
          | exact TopCtx.ext_globs ‹_› (by top_mem)
          | exact fun h => TopCtx.ext_globs ‹_› (by top_mem) (DispatchRep.wglobs_sub _ _ h)))
      return
  evalTactic (← `(tactic| assumption))

/-- `tgn`: a frame side goal, normalised (`¬ (A ∨ B)`, `z ∉ L` and `∧` split), each
part closed by `top_one`. -/
macro "tgn" : tactic => `(tactic| (
  (try simp only [_root_.not_or, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    false_or, Classical.not_not, List.not_mem_nil, not_false_eq_true, and_true, true_and,
    List.map_cons, List.map_nil, List.nil_append, List.append_nil, ne_eq, writesA, writesB,
    optTargetsG]) <;>
  (repeat' apply And.intro) <;> top_one))

end NautyVerified.Proofs.Top
