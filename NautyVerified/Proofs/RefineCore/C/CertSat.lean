import NautyVerified.Proofs.RefineCore.C.Cert
import NautyVerified.Proofs.RefineCore.C.BodyDecode

/-!
# `refine_core` meets its specification

`refineCore_satisfies : RefineCoreSat xi`: the C `refine_core` meets `refineCoreSpec` on every
location, with the certificate `RefineCore.Cert` in its postcondition. It is
`refineCore_satisfies_of` (`C/Cert.lean`) with the footprint premises at entry from
`C/BodyDecode.lean`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Values

variable {xi : ExternalCalls}

/-- The footprint premises at entry. -/
theorem rcEntry_of {n : Nat} {m : CompCert4Lean.Common.Memory.mem} {L : Loc}
    {bR : CompCert4Lean.Common.Values.block} {ctx : Hex.GraphIso.Nauty.Ctx n} {lab ptn : Array Nat}
    {active : Hex.GraphIso.Nauty.VSet n} {numcells : Nat} {aw : Nat → Lib.Integers.int64}
    (hpre : CorePre m L bR ctx lab ptn active numcells aw) :
    RcEntry (n := n) m L bR lab ptn numcells aw :=
  ⟨rcPtrs n L, loadFields_rc hpre.fields,
    locate_rc (by have := hpre.ok.Mlt; omega) (by have := hpre.ok.nlt; omega), rfl, rfl, rfl,
    disjoint_rc hpre, writable_rc hpre, decode_rc hpre⟩

/-- The C `refine_core` meets `refineCoreSpec`. -/
theorem refineCore_satisfies : RefineCoreSat xi :=
  refineCore_satisfies_of rcEntry_of

end NautyVerified.Proofs.Refine
