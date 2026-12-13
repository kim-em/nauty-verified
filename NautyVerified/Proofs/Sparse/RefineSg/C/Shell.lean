import NautyVerified.Proofs.Sparse.RefineSg.C.Select

/-!
# The shellsort of `HITCELL`

`wp_shell`: `h = 1; while (h < hitcells / 3) h = 3 * h + 1;` and Knuth's passes sort
`hcl[0 .. hitcells)` as `shellsort`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base)

variable {xi : ExternalCalls}

theorem wp_shell {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    {K : statement} (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {hc : Nat}
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc))) (hcn : hc ≤ C.P.n)
    (hcl : ∀ i < hc, 0 ≤ s.hcl i ∧ s.hcl i < C.P.n)
    (hK : ∀ le' m', Frame [sparse.id.«h», sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le' →
      MemOk C m' { s with hcl := Sparse.RefineSg.shellsort s.hcl hc } →
      Wp xi sge f K Q empty_env le' m') :
    Wp xi sge f (.Ssequence shellS (.Ssequence shellStartLoop (.Ssequence shellPassesLoop K)))
      Q empty_env le m := by
  sorry

end NautyVerified.Proofs.RefineSg
