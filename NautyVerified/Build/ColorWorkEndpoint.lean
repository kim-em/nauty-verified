import NautyVerified.Build.ColorWorkDecode
import NautyVerified.Build.ColorWorkCertificate

namespace NautyVerified.Build.ColorWorkEndpoint

open Lean Elab Command CompCert4Lean Allocator ColorWorkState

/-- Check the stopped worklist and its decoded graph and tables against the production output. -/
def verify (name : Name) (budget : Nat) (layout initial last fn expected : Term) : CommandElabM Unit := do
  let id := fun n => mkIdent (name ++ n)
  elabCommand (← `(kernel_run $(id `done) using array_get_eq :
    ColorWorkCertificate.next ($layout, $last) = none))
  ColorWorkDecode.verify (name ++ `decoded) last layout expected
  elabCommand (← `(kernel_rfl $(id `budget) :
    RefineAllocation.colorFuel $fn (State.toState $layout $initial) = $(quote budget)))

end NautyVerified.Build.ColorWorkEndpoint
