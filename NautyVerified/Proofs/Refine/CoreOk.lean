import NautyVerified.Proofs.Refine.Wrapper
import NautyVerified.Proofs.RefineCore.C.CertSat

/-!
# `refine_core` meets its specification

`refineCore_satisfies` discharges `RefineCoreOk`, the one hypothesis the dense program's proofs
take for `refine` (Refine/Wrapper.lean). With this instance in scope, `Proofs.Top.main_ok` and
everything built on it need no hypothesis.
-/

namespace NautyVerified.Proofs.Refine

instance : RefineCoreOk := ⟨fun _ => refineCore_satisfies⟩

end NautyVerified.Proofs.Refine
