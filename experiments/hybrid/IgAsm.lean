import IgOuter
import IgSpecProof

/-!
# `isautom_sg_core.S` implements `IsautomSgCore.onBytes`

`ctx_spec` (IgOuter.lean) runs the routine from its entry at the model level; `ig_native` says
the linked bytes meet the byte-level contract `IgNative`.
-/

namespace NautyVerified.Hybrid.IgAsm

open NautyVerified.Hybrid.CellsAsm

variable [Kraken.WellFormedLayout ig]

/-- `isautom_sg_core.S`, linked anywhere, implements `IsautomSgCore.onBytes`. -/
theorem ig_native : IgNative ig.toExecutable :=
  ig_native_of_ctx ctx_spec

end NautyVerified.Hybrid.IgAsm
