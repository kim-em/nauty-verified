import NautyVerified.Build.KernelRun
import Lean.Meta.Tactic.Delta

namespace NautyVerified.Build

open Lean Meta Elab Command

/--
Specialize a closed pass by replacing a subterm using a proved equality.
The generated `name.eq_original` follows by congruence through the expanded
pass body. Expansion stops at the listed definitions' dependencies.
-/
elab "specialize_pass " id:ident " := " pass:ident " via " eqn:ident
    " unfolding " defs:ident,+ : command => do
  let passName ← resolveGlobalConstNoOverload pass
  let eqName ← resolveGlobalConstNoOverload eqn
  let mut names := [passName]
  for id in defs.getElems do names := (← resolveGlobalConstNoOverload id) :: names
  let p := mkConst passName
  let some (_, lhs, rhs) := (← getConstInfo eqName).type.eq? | throwError "expected an equality"
  let body ← liftCoreM <| deltaExpand p names.contains
  let marker := mkFVar ⟨← liftCoreM mkFreshId⟩
  let abstracted := (body.replace fun e => if e == lhs then some marker else none).abstract #[marker]
  unless abstracted.hasLooseBVars do throwError "the expanded pass does not use {lhs}"
  let name := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let template := mkLambda `lookup .default (← inferType lhs) abstracted
    let proof ← mkAppM ``congrArg #[template, mkConst eqName]
    let value := abstracted.instantiate1 rhs
    let ty ← inferType p
    addDecl <| .defnDecl { name, levelParams := [], type := ty, value, hints := .abbrev, safety := .safe }
    let eqType ← mkEq p (mkConst name)
    addDecl <| .thmDecl { name := name ++ `eq_original, levelParams := [], type := eqType, value := proof }

end NautyVerified.Build
