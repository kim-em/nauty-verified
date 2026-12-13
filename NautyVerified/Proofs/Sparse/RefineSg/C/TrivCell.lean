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

/-- The queueing of the smaller fragment. -/
abbrev pushS : statement :=
  (.Ssequence
    (sk
      (.Sifthenelse
        (.Ebinop .Ole
          (.Ebinop .Osub (tv sparse.id.«v2») (tv sparse.id.«v1») tint)
          (.Ebinop .Osub (tv sparse.id.«v3») (tv sparse.id.«v2») tint)
          tint)
        (sk
          (.Sset
            (idOf 725)
            (.Ecast (.Eunop .Onotbool (isA (tv sparse.id.«v1»)) tint) tbool)))
        (.Sset (idOf 725) (ci 0 tint))))
    (.Sifthenelse
      (tv (idOf 725))
      (.Ssequence
        (addA (tv sparse.id.«v1»))
        (.Ssequence
          (.Ssequence
            (sk (.Sset (idOf 723) (tv sparse.id.«nactive»)))
            (.Sset sparse.id.«nactive»
              (.Ebinop .Oadd (tv (idOf 723)) (ci 1 tint) tint)))
          (.Sassign (ix sparse.id.«act» (tv (idOf 723))) (tv sparse.id.«v1»))))
      (.Ssequence
        (addA (tv sparse.id.«v2»))
        (.Ssequence
          (.Ssequence
            (sk (.Sset (idOf 724) (tv sparse.id.«nactive»)))
            (.Sset sparse.id.«nactive»
              (.Ebinop .Oadd (tv (idOf 724)) (ci 1 tint) tint)))
          (.Sassign (ix sparse.id.«act» (tv (idOf 724))) (tv sparse.id.«v2»))))))

abbrev pushIds : List ident := [idOf 725, idOf 723, idOf 724, sparse.id.«nactive»]

theorem wp_push {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {v1 v2 v3 : Nat} (h12 : v1 < v2) (h23 : v2 < v3) (h3n : v3 ≤ C.P.n)
    (hv1t : PTree.get sparse.id.«v1» le = some (.Vint (ir v1)))
    (hv2t : PTree.get sparse.id.«v2» le = some (.Vint (ir v2)))
    (hv3t : PTree.get sparse.id.«v3» le = some (.Vint (ir v3)))
    (hnt : PTree.get sparse.id.«nactive» le = some (.Vint (ir s.nactive)))
    {s' : St} (hd : Sparse.RefineSg.pushSmaller C.P v1 v2 v3 s = some s')
    (hQ : ∀ le' m', Frame pushIds le le' →
      PTree.get sparse.id.«nactive» le' = some (.Vint (ir s'.nactive)) →
      (s'.numcells = s.numcells ∧ s'.mv1 = s.mv1 ∧ s'.mv2 = s.mv2 ∧ s'.longcode = s.longcode) →
      MemOk C m' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f pushS Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  simp only [Sparse.RefineSg.pushSmaller, Sparse.RefineSg.enqueue] at hd
  split at hd
  · rename_i hna
    simp only [Option.some.injEq] at hd
    subst hd
    have fin : ∀ (x : Nat) (t : ident) (le1 : temp_env), Frame pushIds le le1 → t ∈ pushIds →
        x = (if v2 - v1 ≤ v3 - v2 ∧ !Sparse.RefineSg.isElt s.active v1 then v1 else v2) →
        ∀ m', MemOk C m' { s with active := Sparse.RefineSg.addElt s.active x, act := Sparse.RefineSg.upd s.act s.nactive x, nactive := s.nactive + 1 } →
        Q.normal E0 empty_env (PTree.set sparse.id.«nactive» (.Vint (ir ((s.nactive : Int) + 1)))
          (PTree.set t (.Vint (ir s.nactive)) le1)) m' := by
      intro x t le1 hfr ht hx m' hM'
      subst hx
      refine hQ _ m' (Frame.set' (Frame.set' hfr ht _) (by simp) _) ?_ ⟨rfl, rfl, rfl, rfl⟩ hM'
      rw [temps_gss, show ((s.nactive + 1 : Nat) : Int) = (s.nactive : Int) + 1 by omega]
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hv1t, hv2t, hv3t, typeof, cop, ir_sub]
    rw [ir_lt (a := (v3 : Int) - v2) (b := (v2 : Int) - v1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hle : v2 - v1 ≤ v3 - v2
    · simp only [show ¬ ((v3 : Int) - v2 < (v2 : Int) - v1) by omega, decide_false, Bool.not_false, ite_true]
      adv
      apply wp_set_eval
      rw [eval_notIsA hF hM hD (c := v1) (by omega) hv1t]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool]
      have hF1 := hF.frame (xs := pushIds) (Frame.set' (Frame.refl _ _) (by simp) _)
        (le' := PTree.set (idOf 725) (Val.of_bool (!Sparse.RefineSg.isElt s.active v1)) le)
      cases hie : Sparse.RefineSg.isElt s.active v1
      · simp only [Bool.not_false, ite_true]
        rw [hie] at hF1
        exact wp_enq hF1 hM hD (by omega) (by tget; exact hv1t) (by decide) (by decide) (by decide)
          (by decide) hna (by tget; exact hnt)
          (fin v1 (idOf 723) _ (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) (by simp [hle, hie]))
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hie] at hF1
        exact wp_enq hF1 hM hD (by omega) (by tget; exact hv2t) (by decide) (by decide) (by decide)
          (by decide) hna (by tget; exact hnt)
          (fin v2 (idOf 724) _ (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) (by simp [hie]))
    · simp only [show ((v3 : Int) - v2 < (v2 : Int) - v1) by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      apply wp_set_eval
      simp only [Exec.evalExpr]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
      have hF1 := hF.frame (xs := pushIds) (Frame.set' (Frame.refl _ _) (by simp) _)
        (le' := PTree.set (idOf 725) (.Vint (Lib.Integers.Int.repr (zOfInt 0))) le)
      exact wp_enq hF1 hM hD (by omega) (by tget; exact hv2t) (by decide) (by decide) (by decide)
        (by decide) hna (by tget; exact hnt)
        (fin v2 (idOf 724) _ (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) (by simp [hle]))
  · cases hd

end NautyVerified.Proofs.RefineSg
