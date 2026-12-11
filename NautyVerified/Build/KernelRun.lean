import NautyVerified.Source.Unit

/-! Kernel evaluation of closed compiler passes that use well-founded recursion. -/

namespace NautyVerified.Build.KernelRun

open Lean Elab Command Meta

universe u v

-- Unfold the functional a bounded number of times. Since Lean v4.37,
-- `WellFounded.fixF` is defined through `Classical.choice` rather than by
-- `Acc.rec`, so the kernel can no longer evaluate `WellFounded.fix` by reducing
-- an accessibility proof. Structural recursion on the fuel needs no proof
-- reduction. When the fuel runs out, recursion uses the original fixpoint.
private noncomputable def fixFuel {α : Sort u} {C : α → Sort v} {r : α → α → Prop}
    (wf : WellFounded r) (f : ∀ x, (∀ y, r y x → C y) → C x) : Nat → (x : α) → C x
  | 0, x => WellFounded.fix wf f x
  | n + 1, x => f x fun y _ => fixFuel wf f n y

private theorem fixFuel_eq {α : Sort u} {C : α → Sort v} {r : α → α → Prop}
    (wf : WellFounded r) (f : ∀ x, (∀ y, r y x → C y) → C x) :
    ∀ n x, fixFuel wf f n x = WellFounded.fix wf f x
  | 0, _ => rfl
  | n + 1, x => by
    rw [fixFuel, WellFounded.fix_eq]
    exact congrArg (f x) (funext fun y => funext fun _ => fixFuel_eq wf f n y)

private noncomputable def fix {α : Sort u} {C : α → Sort v} {r : α → α → Prop}
    (wf : WellFounded r) (f : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : C x :=
  fixFuel wf f 1000000 x

private theorem fix_eq : @WellFounded.fix.{u,v} = @fix := by
  funext _ _ _ wf f x
  exact (fixFuel_eq wf f _ x).symm

-- Lift the equation through the definitions used by a pass. Each rewritten
-- definition has its own equality theorem so checking one pass does not
-- require unfolding every helper on both sides of a large equation.
private partial def rewritePass (rules : NameMap Name) (name : Name) :
    StateT (NameMap (Option Name)) CommandElabM (Option Name) := do
  if let some cached := (← get).find? name then return cached
  if let some eqn := rules.find? name then return some eqn
  if name == ``WellFounded.fix then return some ``fix_eq
  modify (·.insert name none)
  let some (.defnInfo decl) := (← getEnv).find? name | return none
  let scope := rules.foldl (fun path _ eqn => path ++ eqn) `reduced
  let newName := (← getMainModule) ++ scope ++ name
  let eqName := newName ++ `eq_original
  if !(← getEnv).contains eqName then
    let mut equations := #[]
    for dep in decl.value.getUsedConstants do
      if let some eqn ← rewritePass rules dep then equations := equations.push eqn
    if equations.isEmpty then return none
    let result ← liftTermElabM do
      let mut thms : SimpTheorems := {}
      for eqn in equations do thms ← thms.addConst eqn
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
        (config := {
          instances := true, beta := false, iota := false, zeta := false, dsimp := false, proj := false })
      return (← Meta.simp decl.value ctx).1
    if result.expr == decl.value then return none
    liftCoreM <| addDecl <| .defnDecl { decl with name := newName, value := result.expr }
    let levels := decl.levelParams.map mkLevelParam
    let (type, value) ← liftTermElabM do
      let lhs := mkConst name levels
      let rhs := mkConst newName levels
      return (← mkEq lhs rhs, ← result.proof?.elim (mkEqRefl rhs) pure)
    liftCoreM <| addDecl <| .thmDecl { name := eqName, levelParams := decl.levelParams, type, value }
  modify (·.insert name (some eqName))
  return some eqName

/-- Prove `pass input = expected` for a closed unary pass. The kernel checks
both the rewrite of the pass and the computation on this input. -/
private def proveRun (id : Ident) (rules : Array Ident) (statement : Term) : CommandElabM Unit := do
  let type ← Source.elabType statement
  let name := (← getCurrNamespace) ++ id.getId
  let some (_, .app (.const pass levels) input, rhs) := type.eq?
    | throwError "expected an equation of the form 'pass input = expected'"
  let mut rewrites : NameMap Name := {}
  for rule in rules do
    let eqn ← resolveGlobalConstNoOverload rule
    let some (_, .const lhs _, _) := (← getConstInfo eqn).type.eq?
      | throwErrorAt rule "expected an equality with a constant on its left"
    rewrites := rewrites.insert lhs eqn
  let (some eqName, _) ← (rewritePass rewrites pass).run {}
    | Source.addKernelRfl name type
  let (rewrite, eqType) ← liftTermElabM do
    let rewrite ← mkAppM ``congrFun #[mkConst eqName levels, input]
    let some (_, _, lhs) := (← inferType rewrite).eq?
      | throwError "expected an equality between pass results"
    return (rewrite, ← mkEq lhs rhs)
  let computed := name ++ `computed
  Source.addKernelRfl computed eqType
  let value ← liftTermElabM <| mkEqTrans rewrite (mkConst computed)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }

elab "kernel_run " id:ident " : " statement:term : command =>
  proveRun id #[] statement

elab "kernel_run " id:ident " using " rules:ident,+ " : " statement:term : command =>
  proveRun id rules.getElems statement

end NautyVerified.Build.KernelRun
