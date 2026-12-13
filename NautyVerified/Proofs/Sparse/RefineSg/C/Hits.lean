import NautyVerified.Proofs.Sparse.RefineSg.C.CellHits

/-!
# The hit passes

`wp_hits`: `if (trivsplit)` (`RESETMARKS` of `vm2`, the trivial pass over the
splitter's row) `else` (the nontrivial pass over the splitter cell's rows) runs `hitsSt`.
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

theorem wp_hits {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    {triv : Bool} {isplit : Nat} (hi : isplit < C.P.n)
    (htv : PTree.get sparse.id.«trivsplit» le = some (Val.of_bool triv))
    (hip : PTree.get sparse.id.«isplit» le = some (.Vint (ir isplit)))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir 0)))
    {r : St × Nat} (hr : hitsSt C.P triv isplit s = some r)
    (hQ : ∀ le' m', Fix C le' → StT le' r.1 →
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir r.2)) →
      PTree.get sparse.id.«trivsplit» le' = some (Val.of_bool triv) →
      MemOk C m' r.1 → Q.normal E0 empty_env le' m') :
    Wp xi sge f (sk hitsS) Q empty_env le m := by
  adv
  apply wp_if_eval
  cases triv
  · simp only [Exec.evalExpr, htv, typeof, bool_val_of_bool, Bool.false_eq_true, ite_false]
    simp only [hitsSt, Bool.false_eq_true, ite_false] at hr
    refine wp_cellHitsLoop hF hD hM hI hi hip hhc hT.mv1 hr ?_
    intro le' m' hfr hhc' hM'
    obtain ⟨e1, e2, e3, e4, e5⟩ := cellHits_scal C.P _ _ _ _ hr
    exact hQ le' m' (hF.frame hfr) ⟨by rw [hfr _ (by decide), e1]; exact hT.nactive,
      by rw [hfr _ (by decide), e2]; exact hT.numcells, by rw [hfr _ (by decide), e3]; exact hT.mv1,
      by rw [hfr _ (by decide), e4]; exact hT.mv2, by rw [hfr _ (by decide), e5]; exact hT.longcode⟩
      hhc' (by rw [hfr _ (by decide)]; exact htv) hM'
  · simp only [Exec.evalExpr, htv, typeof, bool_val_of_bool, ite_true]
    refine wp_trivHitsS hF hM hD hT hI hi hip hhc hr ?_
    intro le' m' hF' hT' hhc' htv' hM'
    exact hQ le' m' hF' hT' hhc' (htv'.trans htv) hM'

end NautyVerified.Proofs.RefineSg
