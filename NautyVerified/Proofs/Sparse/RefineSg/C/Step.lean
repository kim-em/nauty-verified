import NautyVerified.Proofs.Sparse.RefineSg.C.Entry

/-!
# One splitter

`wp_step`: the main loop's body `stepS` runs the model's `step`. `inv_step`: `step`
keeps `Inv`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)

variable {xi : ExternalCalls}

/-- `step` keeps `Inv` (a model fact). -/
theorem inv_step {P : Par} {s : St} (hD : Dims P) (hI : Inv P s) (hg : 0 < s.nactive ∧ s.numcells < P.n) :
    Inv P (Sparse.RefineSg.step P s) := by
  sorry

theorem wp_step {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hg : 0 < s.nactive ∧ s.numcells < C.P.n)
    (hQ : ∀ le' m', Fix C le' → MemOk C m' (Sparse.RefineSg.step C.P s) →
      StT le' (Sparse.RefineSg.step C.P s) → Q.normal E0 empty_env le' m') :
    Wp xi sge f stepS Q empty_env le m := by
  sorry

end NautyVerified.Proofs.RefineSg
