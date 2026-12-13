import NautyVerified.Proofs.Sparse.RefineSg.C.TrivCell
import NautyVerified.Proofs.Sparse.RefineSg.C.NtCell

/-!
# The divisions

`wp_div`: `if (trivsplit)` (each hit cell split by `trivCell`, `wp_trivCell`) `else` (each
hit cell split by `ntCell`, `wp_ntCell`) runs `divide`.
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

theorem wp_ntCell : CellSpec xi ntCellS false := wp_ntCell'

theorem wp_div {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    {triv : Bool} {hc : Nat}
    (htv : PTree.get sparse.id.«trivsplit» le = some (Val.of_bool triv))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc))) (hcn : hc ≤ C.P.n)
    (hcl : ∀ i < hc, 0 ≤ s.hcl i ∧ s.hcl i < C.P.n)
    {s' : St} (hd : Sparse.RefineSg.divide C.P triv hc 0 hc s = some s')
    (hQ : ∀ le' m', Fix C le' → StT le' s' → MemOk C m' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f (sk divS) Q empty_env le m := by
  adv
  apply wp_if_eval
  cases triv
  · simp only [Exec.evalExpr, htv, typeof, bool_val_of_bool, Bool.false_eq_true, ite_false]
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr]
    exact wp_divLoop wp_ntCell (hF.frame (xs := [sparse.id.«i»]) (by frm)) hM hD
      (hT.frame (xs := [sparse.id.«i»]) (by frm)) hI (by tget; exact hhc) hcn hcl (by tget) hd hQ
  · simp only [Exec.evalExpr, htv, typeof, bool_val_of_bool, ite_true]
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr]
    exact wp_divLoop wp_trivCell (hF.frame (xs := [sparse.id.«i»]) (by frm)) hM hD
      (hT.frame (xs := [sparse.id.«i»]) (by frm)) hI (by tget; exact hhc) hcn hcl (by tget) hd hQ

end NautyVerified.Proofs.RefineSg
