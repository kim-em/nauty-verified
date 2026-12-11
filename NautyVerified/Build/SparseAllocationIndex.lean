import NautyVerified.Build.SparseAllocation.Rules
import NautyVerified.Source.Unit

namespace NautyVerified.Build.SparseAllocationIndex

open Lean

def globalPrefix := `NautyVerified.Build.sparseRTL.live.global

/-- Resolve exported names before constructing a root-qualified reference.
For example, the second sorting function exports the first one's pass equation. -/
def member (cert field : Name) : CoreM Ident := do
  return Source.rootIdent (← resolveGlobalConstNoOverloadCore (cert ++ field))

/-- Find the certificates by the global on the left of their registered source equations.
The proof namespace can differ from the C name (e.g. a translation-unit-local function). -/
def certificates : CoreM (NameMap Name) := do
  let some ext ← Meta.getSimpExtension? `sparse_allocation | throwError "missing sparse_allocation simp set"
  let mut result : NameMap Name := {}
  let rules := (← ext.getTheorems).lemmaNames
  for origin in rules.toList do
    let .decl thm .. := origin | continue
    let some (_, .const global _, _) := (← getConstInfo thm).type.eq? | continue
    unless globalPrefix.isPrefixOf global do continue
    let cert := thm.getPrefix
    let pass ← resolveGlobalConstNoOverloadCore (cert ++ `transf_eq)
    unless rules.contains (.decl pass) do throwError "missing registered pass equation {pass} for {global}"
    result := result.insert global cert
  return result

end NautyVerified.Build.SparseAllocationIndex
