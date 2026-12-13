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

/-- The model's split bookkeeping after the write-back (`v3 = v2 + k`). -/
def trivTailM (P : Par) (v1 v2 k : Nat) (s : St) : Option St :=
  if v2 ≠ v2 + k ∧ v2 ≠ v1 then
    let s := { s with numcells := Sparse.RefineSg.i32 (s.numcells + 1) }
    let s := if v2 = v1 + 1 then { s with cst := Sparse.RefineSg.upd s.cst (s.lab v1).toNat P.n } else s
    let s := if v2 + k = v2 + 1 then { s with cst := Sparse.RefineSg.upd s.cst (s.lab v2).toNat P.n } else s
    let s := { s with ptn := Sparse.RefineSg.upd s.ptn (v2 - 1) P.level, longcode := Sparse.RefineSg.mash s.longcode v2 }
    Sparse.RefineSg.pushSmaller P v1 v2 (v2 + k) s
  else some s

abbrev ttIds : List ident :=
  [idOf 726, sparse.id.«numcells», sparse.id.«longcode», idOf 725, idOf 723, idOf 724, sparse.id.«nactive»]

theorem LabR.ite {P : Par} {c : Prop} [Decidable c] {s t : St} (hs : LabR P s.lab) (ht : t.lab = s.lab) :
    LabR P (if c then t else s).lab := by
  split
  · rw [ht]; exact hs
  · exact hs

theorem wp_trivTail {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hlab : LabR C.P s.lab)
    {v1 v2 k : Nat} (h12 : v1 ≤ v2) (hend : v2 + k ≤ C.P.n) (hv1n : v1 < C.P.n)
    (hv1t : PTree.get sparse.id.«v1» le = some (.Vint (ir v1)))
    (hv2t : PTree.get sparse.id.«v2» le = some (.Vint (ir v2)))
    (hv3t : PTree.get sparse.id.«v3» le = some (.Vint (ir ((v2 + k : Nat) : Int))))
    (hT : StT le s) (hcode : s.longcode < 2 ^ 63)
    {s' : St} (hd : trivTailM C.P v1 v2 k s = some s')
    (hQ : ∀ le' m', Frame ttIds le le' → StT le' s' → MemOk C m' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f (.Ssequence
      (sk (.Sifthenelse (.Ebinop .One (tv sparse.id.«v2») (tv sparse.id.«v3») tint)
        (sk (.Sset (idOf 726) (.Ecast (.Ebinop .One (tv sparse.id.«v2») (tv sparse.id.«v1») tint) tbool)))
        (.Sset (idOf 726) (ci 0 tint))))
      (.Sifthenelse (tv (idOf 726))
        (.Ssequence (incr sparse.id.«numcells»)
          (.Ssequence
            (sk (.Sifthenelse (.Ebinop .Oeq (tv sparse.id.«v2») (.Ebinop .Oadd (tv sparse.id.«v1») (ci 1 tint) tint) tint)
              (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«v1»))) (tv sparse.id.«n»))) .Sskip))
            (.Ssequence
              (sk (.Sifthenelse (.Ebinop .Oeq (tv sparse.id.«v3») (.Ebinop .Oadd (tv sparse.id.«v2») (ci 1 tint) tint) tint)
                (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«v2»))) (tv sparse.id.«n»))) .Sskip))
              (.Ssequence
                (sk (.Sassign (ix sparse.id.«ptn» (.Ebinop .Osub (tv sparse.id.«v2») (ci 1 tint) tint)) (tv sparse.id.«level»)))
                (.Ssequence (sk (mashS (tv sparse.id.«v2»))) pushS)))))
        .Sskip)) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  unfold trivTailM at hd
  adv
  apply wp_if_eval
  simp only [Exec.evalExpr, hv2t, hv3t, typeof, cop]
  rw [ir_eq (a := (v2 : Int)) (b := ((v2 + k : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hk : k = 0
  · subst hk
    rw [if_neg (by omega)] at hd
    simp only [Option.some.injEq] at hd
    subst hd
    simp only [Nat.add_zero, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    apply wp_set_eval
    simp only [Exec.evalExpr]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
    apply wp_skip
    exact hQ _ _ (Frame.set' (Frame.refl ttIds _) (by simp) _) (hT.frame (Frame.set' (Frame.refl [idOf 726] _) (by simp) _)) hM
  · simp only [show ¬ ((v2 : Int) = ((v2 + k : Nat) : Int)) by omega, decide_false, Bool.not_false, ite_true]
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hv2t, hv1t, typeof, cop]
    rw [ir_eq (a := (v2 : Int)) (b := (v1 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp only [cast_bool]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool]
    by_cases h21 : v2 = v1
    · subst h21
      rw [if_neg (by omega)] at hd
      simp only [Option.some.injEq] at hd
      subst hd
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      apply wp_skip
      exact hQ _ _ (Frame.set' (Frame.refl ttIds _) (by simp) _) (hT.frame (Frame.set' (Frame.refl [idOf 726] _) (by simp) _)) hM
    · rw [if_pos ⟨by omega, h21⟩] at hd
      simp only [show ¬ ((v2 : Int) = (v1 : Int)) by omega, decide_false, Bool.not_false, ite_true]
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr]
      rw [show PTree.get sparse.id.«numcells» _ = some (.Vint (ir s.numcells)) by tget; exact hT.numcells]
      simp only [typeof, cop, ir_add]
      have hM1 : MemOk C m { s with numcells := Sparse.RefineSg.i32 (s.numcells + 1) } := hM.scal _ _ _ _ _
      apply wp_seq; simp only [seqPost, Post.after]
      refine wp_cstIfN (hF.frame (xs := [sparse.id.«numcells», idOf 726]) ?fa) hM1 hD hlab
        (a := sparse.id.«v2») (b := sparse.id.«v1») (va := v2) (vb := v1) hv1n (by omega) ?ha ?hb ?_
      case fa => frm
      case ha => tget; exact hv2t
      case hb => tget; exact hv1t
      intro m2 hM2
      apply wp_seq; simp only [seqPost, Post.after]
      refine wp_cstIfN (hF.frame (xs := [sparse.id.«numcells», idOf 726]) ?fa) hM2 hD
        (LabR.ite hlab rfl) (a := sparse.id.«v3») (b := sparse.id.«v2») (va := v2 + k) (vb := v2)
        (by omega) hend ?ha ?hb ?_
      case fa => frm
      case ha => tget; exact hv3t
      case hb => tget; exact hv2t
      intro m3 hM3
      adv
      refine wp_storeI hM3.ptn hn (by tget; exact hF.ptn) (c := v2 - 1) (by omega) ?_ rfl
        (x := C.P.level) (by simp only [Exec.evalExpr]; tget; exact hF.level) rfl ?_
      · simp only [Exec.evalExpr]
        rw [show PTree.get sparse.id.«v2» _ = some (.Vint (ir v2)) by tget; exact hv2t]
        simp only [typeof, cop, ir_sub]
        rw [show ((v2 : Int) - 1) = ((v2 - 1 : Nat) : Int) by omega]
      intro m4 hst4 harr4
      have hM4 := hM3.setPtn (by omega) hst4 harr4
      adv
      refine wp_mashI (i := (v2 : Int)) (l := s.longcode) (by tget; exact hT.longcode) hcode
        (by simp only [Exec.evalExpr]; tget; exact hv2t) rfl ⟨by omega, by omega⟩ ?_
      refine wp_push (hF.frame (xs := [sparse.id.«longcode», sparse.id.«numcells», idOf 726]) ?fa)
        ?hm hD (v1 := v1) (v2 := v2) (v3 := v2 + k) (by omega) (by omega) hend
        ?h1 ?h2 ?h3 ?h4 hd ?_
      case fa => frm
      case h1 => tget; exact hv1t
      case h2 => tget; exact hv2t
      case h3 => tget; exact hv3t
      case h4 => tget; (try dsimp only); split <;> (try split) <;> exact hT.nactive
      case hm => exact hM4.scal _ _ _ _ _
      intro le5 m5 hfr5 hnt5 ⟨e1, e2, e3, e4⟩ hM5
      have hsub : ∀ z, z ∈ pushIds → z ∈ ttIds := by decide
      have g : ∀ z, z ∉ ttIds → PTree.get z le5 = PTree.get z le := fun z hz => by
        rw [hfr5 z (fun h => hz (hsub z h))]
        repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
      refine hQ le5 m5 g ⟨hnt5, ?_, ?_, ?_, ?_⟩ hM5
      · rw [hfr5 _ (by decide), e1]; tget
        (try dsimp only)
        split <;> (try split) <;> simp only [ir_i32]
      · rw [g _ (by decide), e2]; (try dsimp only); split <;> (try split) <;> exact hT.mv1
      · rw [g _ (by decide), e3]; (try dsimp only); split <;> (try split) <;> exact hT.mv2
      · rw [hfr5 _ (by decide), e4]; tget
        (try dsimp only)
        split <;> (try split) <;> rfl

abbrev tcPre : List ident :=
  [idOf 716, sparse.id.«v2», idOf 717, sparse.id.«v1», sparse.id.«j», sparse.id.«longcode», sparse.id.«k»]

theorem wp_trivCell : CellSpec xi trivCellS true := by
  intro f Q le m C s i hc s' hF hM hD hT hI hcn hcl hi hit hhc hd hQ
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  simp only [ite_true] at hd
  have hcli := hcl i hi
  have hv1 : (((s.hcl i).toNat : Nat) : Int) = s.hcl i := Int.toNat_of_nonneg hcli.1
  have hv1n : (s.hcl i).toNat < C.P.n := by omega
  generalize hV1 : (s.hcl i).toNat = v1 at hv1 hv1n hd
  -- the prologue
  adv
  apply wp_set_eval
  rw [Exec.evalExpr, eval_ix hM.hcl hn hF.hcl (c := i) (by omega) (by simp only [Exec.evalExpr]; exact hit) rfl]
  simp only [RefineCells.I32, typeof, cast_int_self, ← hv1]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  apply wp_set_eval
  simp (disch := decide) only [Exec.evalExpr, temps_gso, temps_gss, typeof, cast_int_self]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  apply wp_set_eval
  simp (disch := decide) only [Exec.evalExpr, temps_gso, temps_gss]
  adv
  refine wp_mashI (i := (v1 : Int)) (by tget; exact hT.longcode) hI.code
    (by simp only [Exec.evalExpr]; tget) rfl ⟨by omega, by omega⟩ ?_
  adv
  apply wp_set_eval
  simp only [Exec.evalExpr]
  adv
  refine wp_trivScan (s := s) (v1 := v1) (hF.frame (xs := tcPre) ?f1) hM hD hI hv1n (by tget) (by tget) (by tget)
    (by tget; exact hT.mv2) ?_
  case f1 => frm
  intro le1 m1 lab hits v2 k j hfr1 hrs h12 hvk hjn hlab hhits hkt1 hv2t1 hM1
  simp only [Sparse.RefineSg.trivCell] at hd
  rw [hrs] at hd
  simp only at hd
  have hF1 : Fix C le1 := (hF.frame (xs := tcPre) (by frm)).frame hfr1
  have hk31 : k < 2147483648 := by omega
  adv
  refine wp_mashI (i := (k : Int)) (l := Sparse.RefineSg.mash s.longcode v1)
    (by rw [hfr1 _ (by decide)]; tget) (by have := mash_lt s.longcode v1; omega)
    (by simp only [Exec.evalExpr]; exact hkt1) rfl ⟨by omega, by omega⟩ ?_
  adv
  apply wp_set_eval
  simp only [Exec.evalExpr]
  rw [show PTree.get sparse.id.«v2» _ = some (.Vint (ir v2)) by tget; exact hv2t1]
  adv
  refine wp_trivBack (s := { s with lab := lab, hits := hits, longcode := Sparse.RefineSg.mash (Sparse.RefineSg.mash s.longcode v1) k })
    (k0 := k) (v2 := v2) (hF1.frame (xs := [sparse.id.«v3», sparse.id.«longcode»]) ?fb) (hM1.scal _ _ _ _ _) hD hhits
    (by omega) hlab ?hk ?hv2 ?hv3 ?_
  case fb => frm
  case hk => tget; exact hkt1
  case hv2 => tget; exact hv2t1
  case hv3 => tget
  intro le3 m3 hfr3 hlab3 hv3t3 hM3
  have G : ∀ z, z ∉ tbIds → z ∉ [sparse.id.«v3», sparse.id.«longcode»] → z ∉ tsIds → z ∉ tcPre →
      PTree.get z le3 = PTree.get z le := by
    intro z h1 h2 h3 h4
    rw [hfr3 z h1]
    repeat rw [temps_gso (h := fun e => h2 (by subst e; simp))]
    rw [hfr1 z h3]
    repeat rw [temps_gso (h := fun e => h4 (by subst e; simp))]
  have hF3 : Fix C le3 := hF.frame (xs := tbIds ++ [sparse.id.«v3», sparse.id.«longcode»] ++ tsIds ++ tcPre)
    (fun z hz => G z (fun h => hz (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl h))))
      (fun h => hz (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr h))))
      (fun h => hz (by simp only [List.mem_append]; exact Or.inl (Or.inr h)))
      (fun h => hz (by simp only [List.mem_append]; exact Or.inr h)))
  have hl3 : PTree.get sparse.id.«longcode» le3 = some (.Vlong (lr
      (Sparse.RefineSg.mash (Sparse.RefineSg.mash s.longcode v1) k : Nat))) := by
    rw [hfr3 _ (by decide)]; tget
  refine wp_trivTail (v1 := v1) (v2 := v2) (k := k) hF3 hM3 hD hlab3 h12 (by omega) hv1n
    (by rw [hfr3 _ (by decide)]; tget; rw [hfr1 _ (by decide)]; tget)
    (by rw [hfr3 _ (by decide)]; tget; exact hv2t1) hv3t3
    ⟨by rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hT.nactive,
     by rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hT.numcells,
     by rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hT.mv1,
     by rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hT.mv2, hl3⟩
    (by show Sparse.RefineSg.mash (Sparse.RefineSg.mash s.longcode v1) k < 2 ^ 63
        have := mash_lt (Sparse.RefineSg.mash s.longcode v1) k; omega) hd ?_
  intro le4 m4 hfr4 hT4 hM4
  exact (hQ le4 m4 (hF3.frame hfr4) hT4
    (by rw [hfr4 _ (by decide), G _ (by decide) (by decide) (by decide) (by decide)])
    (by rw [hfr4 _ (by decide), G _ (by decide) (by decide) (by decide) (by decide)]) hM4).1

end NautyVerified.Proofs.RefineSg
