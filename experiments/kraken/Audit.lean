import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-- Reject missing theorems, proof holes and axioms outside the parent project's allowlist. -/
elab "#audit " decl:ident : command => do
  let name ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo decl)
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms name do
    unless allowed.contains ax do throwError "{name} depends on {ax}"
