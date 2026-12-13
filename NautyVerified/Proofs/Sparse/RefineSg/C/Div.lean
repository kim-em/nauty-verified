import NautyVerified.Proofs.Sparse.RefineSg.C.Select

/-!
# The divisions

`wp_div`: `if (trivsplit)` (each hit cell split by `trivCell`) `else` (each hit cell split
by `ntCell`: the counts' runs, `sortindirect`, the fragments, the biggest fragment kept out
of the queue) runs `divide`.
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

theorem wp_div {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    {triv : Bool} {hc : Nat}
    (htv : PTree.get sparse.id.«trivsplit» le = some (Val.of_bool triv))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc))) (hcn : hc ≤ C.P.n)
    (hcl : ∀ i < hc, 0 ≤ s.hcl i ∧ s.hcl i < C.P.n)
    {s' : St} (hd : Sparse.RefineSg.divide C.P triv hc 0 hc s = some s')
    (hQ : ∀ le' m', Fix C le' → StT le' s' → MemOk C m' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f (sk divS) Q empty_env le m := by
  sorry

end NautyVerified.Proofs.RefineSg
