import NautyVerified.Proofs.Sparse.RefineSg.C.TrivScan
import NautyVerified.Proofs.Sparse.RefineSg.C.Div

/-!
# The trivial division of one hit cell

`wp_trivCell`: `trivCellS` runs `trivCell` (the scan, the write-back, and the split's
bookkeeping: `numcells`, the singleton `cst`s, `ptn`, `MASH`, the smaller fragment queued).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base W64 w2l bv64_w2l)

variable {xi : ExternalCalls}

/-- `(bool) !NV_ISA(c)`. -/
theorem eval_notIsA {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) {y : ident} {c : Nat} (hc : c < C.P.n)
    (hy : PTree.get y le = some (.Vint (ir c))) :
    Exec.evalExpr sge e le m (.Ecast (.Eunop .Onotbool (isA (tv y)) tint) tbool) =
      some (Val.of_bool (!Sparse.RefineSg.isElt s.active c)) := by
  have hm : C.P.m < 2147483648 := by have := hD.m_lt; omega
  have hc64 : c / 64 < C.P.m := by have := hD.n_le; omega
  have hc' : c < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have ha : Exec.evalExpr sge e le m (tv y) = some (.Vint (ir c)) := by simp only [Exec.evalExpr, hy]
  have hand : Exec.evalExpr sge e le m (.Ebinop .Oand (aword (tv y)) (nvBit (tv y)) tulong) =
      some (.Vlong (Int64.and (w2l (s.active (c / 64))) (w2l (Sparse.RefineSg.bit c)))) := by
    rw [Exec.evalExpr, eval_aword hM.as hm hF.as hc64 hc' ha rfl, eval_nvBit hc' ha rfl]
    simp only [typeof, cop]
  rw [Exec.evalExpr, Exec.evalExpr, Exec.evalExpr, hand]
  simp only [Exec.evalExpr, typeof, cop]
  have e0 : cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 0)) = Int64.zero := rfl
  rw [e0, bv64_eq, bv64_and, bv64_w2l, bv64_w2l, bv64_zero]
  unfold Sparse.RefineSg.isElt
  by_cases hz : s.active (c / 64) &&& Sparse.RefineSg.bit c = 0
  · simp only [hz, decide_true, Bool.not_true, bne_self_eq_false, Bool.not_false]
    rfl
  · have hz' : (s.active (c / 64) &&& Sparse.RefineSg.bit c != 0) = true := by simpa using hz
    simp only [hz, hz', decide_false, Bool.not_false, Bool.not_true]
    rfl

/-- `if (a == b + 1) cst[lab[b]] = n;` -/
theorem wp_cstIfN {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hlab : LabR C.P s.lab) {a b : ident}
    {va vb : Nat} (hb : vb < C.P.n) (hva : va ≤ C.P.n)
    (hat : PTree.get a le = some (.Vint (ir va))) (hbt : PTree.get b le = some (.Vint (ir vb)))
    (hQ : ∀ m', MemOk C m' (if va = vb + 1 then { s with cst := Sparse.RefineSg.upd s.cst (s.lab vb).toNat C.P.n } else s) →
      Q.normal E0 empty_env le m') :
    Wp xi sge f (sk (.Sifthenelse (.Ebinop .Oeq (tv a) (.Ebinop .Oadd (tv b) (ci 1 tint) tint) tint)
      (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv b))) (tv sparse.id.«n»))) .Sskip)) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  adv
  apply wp_if_eval
  simp only [Exec.evalExpr, hat, hbt, typeof, cop, ir_add]
  rw [ir_eq (a := (va : Int)) (b := (vb : Int) + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases he : va = vb + 1
  · simp only [show (va : Int) = (vb : Int) + 1 by omega, decide_true, ite_true]
    adv
    have hl := hlab vb hb
    have hc : (s.lab vb).toNat < C.P.n := by omega
    refine wp_storeI hM.cst hn hF.cst hc (eval_labY hF hM hD hlab hb hbt) rfl (x := C.P.n)
      (by simp only [Exec.evalExpr, hF.n]) rfl ?_
    intro m' hst harr
    exact hQ m' (by rw [if_pos he]; exact hM.setCst hc hst harr)
  · simp only [show ¬ (va : Int) = (vb : Int) + 1 by omega, decide_false, Bool.false_eq_true, ite_false]
    apply wp_skip
    exact hQ m (by rw [if_neg he]; exact hM)

/-- `NV_ADDA(x); act[nactive++] = x;` -/
theorem wp_enq {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {y : ident} {x : Nat} (hx : x < C.P.n)
    (hy : PTree.get y le = some (.Vint (ir x))) {t : ident} (hyn : y ≠ sparse.id.«nactive») (hyt : y ≠ t)
    (ht : t ≠ sparse.id.«nactive») (hta : sparse.id.«act» ≠ t) (hna : s.nactive < C.P.n)
    (hnt : PTree.get sparse.id.«nactive» le = some (.Vint (ir s.nactive)))
    (hQ : ∀ m', MemOk C m' { s with active := Sparse.RefineSg.addElt s.active x, act := Sparse.RefineSg.upd s.act s.nactive x, nactive := s.nactive + 1 } →
      Q.normal E0 empty_env (PTree.set sparse.id.«nactive» (.Vint (ir ((s.nactive : Int) + 1)))
        (PTree.set t (.Vint (ir s.nactive)) le)) m') :
    Wp xi sge f (.Ssequence (addA (tv y)) (.Ssequence (.Ssequence (sk (.Sset t (tv sparse.id.«nactive»)))
      (.Sset sparse.id.«nactive» (.Ebinop .Oadd (tv t) (ci 1 tint) tint)))
      (.Sassign (ix sparse.id.«act» (tv t)) (tv y)))) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hm : C.P.m < 2147483648 := by have := hD.m_lt; omega
  have hc64 : x / 64 < C.P.m := by have := hD.n_le; omega
  have hc' : x < 2147483648 := by omega
  have ha : Exec.evalExpr sge empty_env le m (tv y) = some (.Vint (ir x)) := by
    simp only [Exec.evalExpr, hy]
  apply wp_seq; simp only [seqPost, Post.after]
  adv
  refine wp_storeA hM.as hm hF.as hc64 hc' ha rfl (eval_orA hM.as hm hF.as hc64 hc' ha rfl) rfl ?_
  intro m1 hst1 harr1
  have hM1 := hM.setAs hc64 hst1 harr1
  adv
  apply wp_set_eval
  simp only [Exec.evalExpr, hnt]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
  have hact : PTree.get sparse.id.«act» (PTree.set sparse.id.«nactive» (.Vint (ir ((s.nactive : Int) + 1)))
      (PTree.set t (.Vint (ir s.nactive)) le)) = some (.Vptr C.bact C.oact) := by
    rw [temps_gso (h := by decide), temps_gso (h := hta)]
    exact hF.aq
  have hyv : PTree.get y (PTree.set sparse.id.«nactive» (.Vint (ir ((s.nactive : Int) + 1)))
      (PTree.set t (.Vint (ir s.nactive)) le)) = some (.Vint (ir x)) := by
    rw [temps_gso (h := hyn), temps_gso (h := hyt)]
    exact hy
  refine wp_storeI hM1.aq hn hact (c := s.nactive) hna
    (by simp only [Exec.evalExpr]; rw [temps_gso (h := ht), temps_gss]) rfl (x := x)
    (by simp only [Exec.evalExpr]; exact hyv) rfl ?_
  intro m2 hst2 harr2
  exact hQ m2 ((hM1.setAq hna hst2 harr2).scal (s.nactive + 1) _ _ _ _)

end NautyVerified.Proofs.RefineSg
