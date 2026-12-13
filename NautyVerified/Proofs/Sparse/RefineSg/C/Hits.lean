import NautyVerified.Proofs.Sparse.RefineSg.C.Marks
import NautyVerified.Proofs.Sparse.RefineSg.C.Select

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
  sorry

end NautyVerified.Proofs.RefineSg
