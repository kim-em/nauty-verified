import NautyVerified.Source.Dense

/-!
# C functions whose calls are recorded whole

`Steps` (in `Logic/Triple.lean`) records every call of the functions listed here
as one silent call with a certificate. It does this for `nextelement` through
its own `leaf` constructor. A replacement of the function can then take the
place of each call, as route (b) of `experiments/hybrid` does for
`nextelement`.

The certificate relates a call's arguments and entry memory to its result and
exit memory. It is the function's specification, and it must be definable
before the program logic. `satisfies_internal` obliges a function's proof to
produce the certificate from its specification. The registry is empty until a
function is replaced. While it is empty, every obligation is discharged by
default.
-/

namespace NautyVerified.Logic

open CompCert4Lean CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory

/-- A function whose calls `Steps` records whole, and the certificate each
recorded call carries: arguments, entry memory, result and exit memory. -/
structure RecordedFunction where
  fn : function
  cert : genv → List val → mem → val → mem → Prop

/-- The recorded functions, besides `nextelement`. -/
def recordedFunctions : List RecordedFunction := []

/-- Not a recorded function. -/
def Unrecorded (f : function) : Prop := ∀ R ∈ recordedFunctions, R.fn ≠ f

/-- A function whose parameter names differ from every recorded function's is
not recorded. The check runs in the kernel. -/
theorem unrecorded_of_params {f : function}
    (h : (recordedFunctions.all fun R => R.fn.fn_params.map Prod.fst != f.fn_params.map Prod.fst) = true) :
    Unrecorded f := by
  intro R hR eq
  have := List.all_eq_true.mp h R hR
  simp [eq] at this

end NautyVerified.Logic
