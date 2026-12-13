import NautyVerified.Proofs.Sparse.RefineSg.C.NtExtra

/-!
# The nontrivial division of one hit cell

`wp_ntCell'`: `ntCellS` against the model's `ntCell` (`CellSpec xi ntCellS false`).
`wp_push'` is `TrivCell`'s `wp_push` for `ntCellS`'s own temporaries.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base fofs_unsigned I32 W64 w2l bv64_w2l)

variable {xi : ExternalCalls}

/-- The queueing of the smaller fragment (`ntCellS`'s copy, temporaries 730-732). -/
abbrev pushS' : statement :=
  (.Ssequence
    (sk
      (.Sifthenelse
        (.Ebinop .Ole
          (.Ebinop .Osub (tv sparse.id.«v2») (tv sparse.id.«v1») tint)
          (.Ebinop .Osub (tv sparse.id.«v3») (tv sparse.id.«v2») tint)
          tint)
        (sk
          (.Sset
            (idOf 732)
            (.Ecast (.Eunop .Onotbool (isA (tv sparse.id.«v1»)) tint) tbool)))
        (.Sset (idOf 732) (ci 0 tint))))
    (.Sifthenelse
      (tv (idOf 732))
      (.Ssequence
        (addA (tv sparse.id.«v1»))
        (.Ssequence
          (.Ssequence
            (sk (.Sset (idOf 730) (tv sparse.id.«nactive»)))
            (.Sset sparse.id.«nactive»
              (.Ebinop .Oadd (tv (idOf 730)) (ci 1 tint) tint)))
          (.Sassign (ix sparse.id.«act» (tv (idOf 730))) (tv sparse.id.«v1»))))
      (.Ssequence
        (addA (tv sparse.id.«v2»))
        (.Ssequence
          (.Ssequence
            (sk (.Sset (idOf 731) (tv sparse.id.«nactive»)))
            (.Sset sparse.id.«nactive»
              (.Ebinop .Oadd (tv (idOf 731)) (ci 1 tint) tint)))
          (.Sassign (ix sparse.id.«act» (tv (idOf 731))) (tv sparse.id.«v2»))))))

abbrev pushIds' : List ident := [idOf 732, idOf 730, idOf 731, sparse.id.«nactive»]

theorem wp_push' {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {v1 v2 v3 : Nat} (h12 : v1 < v2) (h23 : v2 < v3) (h3n : v3 ≤ C.P.n)
    (hv1t : PTree.get sparse.id.«v1» le = some (.Vint (ir v1)))
    (hv2t : PTree.get sparse.id.«v2» le = some (.Vint (ir v2)))
    (hv3t : PTree.get sparse.id.«v3» le = some (.Vint (ir v3)))
    (hnt : PTree.get sparse.id.«nactive» le = some (.Vint (ir s.nactive)))
    {s' : St} (hd : Sparse.RefineSg.pushSmaller C.P v1 v2 v3 s = some s')
    (hQ : ∀ le' m', Frame pushIds' le le' →
      PTree.get sparse.id.«nactive» le' = some (.Vint (ir s'.nactive)) →
      (s'.numcells = s.numcells ∧ s'.mv1 = s.mv1 ∧ s'.mv2 = s.mv2 ∧ s'.longcode = s.longcode) →
      MemOk C m' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f pushS' Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  simp only [Sparse.RefineSg.pushSmaller, Sparse.RefineSg.enqueue] at hd
  split at hd
  · rename_i hna
    simp only [Option.some.injEq] at hd
    subst hd
    have fin : ∀ (x : Nat) (t : ident) (le1 : temp_env), Frame pushIds' le le1 → t ∈ pushIds' →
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
      have hF1 := hF.frame (xs := pushIds') (Frame.set' (Frame.refl _ _) (by simp) _)
        (le' := PTree.set (idOf 732) (Val.of_bool (!Sparse.RefineSg.isElt s.active v1)) le)
      cases hie : Sparse.RefineSg.isElt s.active v1
      · simp only [Bool.not_false, ite_true]
        rw [hie] at hF1
        exact wp_enq hF1 hM hD (by omega) (by tget; exact hv1t) (by decide) (by decide) (by decide)
          (by decide) hna (by tget; exact hnt)
          (fin v1 (idOf 730) _ (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) (by simp [hle, hie]))
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hie] at hF1
        exact wp_enq hF1 hM hD (by omega) (by tget; exact hv2t) (by decide) (by decide) (by decide)
          (by decide) hna (by tget; exact hnt)
          (fin v2 (idOf 731) _ (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) (by simp [hie]))
    · simp only [show ((v3 : Int) - v2 < (v2 : Int) - v1) by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      apply wp_set_eval
      simp only [Exec.evalExpr]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
      have hF1 := hF.frame (xs := pushIds') (Frame.set' (Frame.refl _ _) (by simp) _)
        (le' := PTree.set (idOf 732) (.Vint (Lib.Integers.Int.repr (zOfInt 0))) le)
      exact wp_enq hF1 hM hD (by omega) (by tget; exact hv2t) (by decide) (by decide) (by decide)
        (by decide) hna (by tget; exact hnt)
        (fin v2 (idOf 731) _ (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) (by simp [hle]))
  · cases hd


/-- The temporaries `ntCellS` writes. -/
abbrev ntIds : List ident :=
  [sparse.id.«v1», sparse.id.«w1», sparse.id.«longcode», sparse.id.«v2», idOf 727, sparse.id.«w2», idOf 728,
   sparse.id.«j», sparse.id.«v3», sparse.id.«k», sparse.id.«numcells»] ++ dsIds ++ pushIds' ++ exIds

theorem wp_ntCell' : CellSpec xi ntCellS false := by
  intro f Q le m C s i hc s' hF hM hD hT hI hcn hcl hi hit hhc hd hQ
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have ii : ∀ a : Int, -2147483648 ≤ a → a < 2147483648 → InInt a := fun _ h1 h2 => ⟨h1, h2⟩
  simp only [Bool.false_eq_true, ite_false] at hd
  have hcli := hcl i hi
  have hv1 : (((s.hcl i).toNat : Nat) : Int) = s.hcl i := Int.toNat_of_nonneg hcli.1
  have hv1n : (s.hcl i).toNat < C.P.n := by omega
  generalize hV1 : (s.hcl i).toNat = v1 at hv1 hv1n hd
  unfold Sparse.RefineSg.ntCell at hd
  dsimp only at hd
  have hl1 := hI.lab v1 hv1n
  have hw1 : InInt (s.hits (s.lab v1).toNat) := hI.hits _
  -- the prologue
  adv
  refine wp_setE (v := .Vint (ir (v1 : Int)))
    (by rw [eval_ix hM.hcl hn hF.hcl (c := i) (by omega) (eval_tv hit) rfl]; simp only [RefineCells.I32, hv1]) ?_
  adv
  refine wp_setE (v := .Vint (ir (s.hits (s.lab v1).toNat)))
    (eval_hitsLab hF.st hM hD hv1n hl1 (eval_tv (by tget)) rfl) ?_
  adv
  refine wp_mashI (i := (v1 : Int)) (by tget; exact hT.longcode) hI.code (eval_tv (by tget)) rfl
    (ii _ (by omega) (by omega)) ?_
  adv
  refine wp_setE (v := .Vint (ir ((v1 + 1 : Nat) : Int))) (by evq []) ?_
  dsimp only
  have hM0 : MemOk C m { s with longcode := Sparse.RefineSg.mash s.longcode v1 } :=
    hM.scal s.nactive _ s.numcells s.mv1 s.mv2
  have hI0 := hI.wMash (v1 : Int)
  generalize hv2 : Sparse.RefineSg.sameRun C.P s.lab s.ptn s.hits (s.hits (s.lab v1).toNat) (C.P.n - v1) (v1 + 1) = v2
    at hd
  have q1 : v1 + 1 ≤ v2 := hv2 ▸ sameRun_ge _ _ _ _ _ _
  have q2 : v2 ≤ C.P.n := hv2 ▸ sameRun_le hI.last _ _ (by omega) (by omega)
  seq1
  refine wp_sameRun (s := { s with longcode := Sparse.RefineSg.mash s.longcode v1 }) (hF.frame (xs := ntIds) ?f0)
    hM0 hD hI0 hv1n hw1 (by tget) (by tget) ?_
  case f0 => frm
  intro le1 hfr1 hv2_1
  rw [hv2] at hv2_1
  have hf1 : Frame ntIds le le1 := fun z hz => by
    rw [hfr1 z (nmem_sub (by decide) hz)]
    repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
  have hF1 := hF.frame hf1
  dsimp only
  adv
  apply wp_if_eval
  rw [Exec.evalExpr, eval_ptnI hF1 hM0 hD (c := v2 - 1) (by omega) (eval_sub1 (by omega) hv2_1) rfl, eval_tv hF1.level]
  simp only [typeof, cop]
  rw [ir_lt hD.lev (hI.ptn _)]
  have hT1 : StT le1 { s with longcode := Sparse.RefineSg.mash s.longcode v1 } :=
    ⟨by rw [hfr1 _ (by decide)]; tget; exact hT.nactive, by rw [hfr1 _ (by decide)]; tget; exact hT.numcells,
      by rw [hfr1 _ (by decide)]; tget; exact hT.mv1, by rw [hfr1 _ (by decide)]; tget; exact hT.mv2,
      by rw [hfr1 _ (by decide)]; tget⟩
  by_cases hp : s.ptn (v2 - 1) ≤ C.P.level
  · simp only [show ¬ C.P.level < s.ptn (v2 - 1) by omega, decide_false, Bool.not_false, ite_true]
    rw [if_pos hp] at hd
    have hd' := Option.some.inj hd
    subst hd'
    apply wp_continue
    exact (hQ le1 m hF1 hT1 (hf1 _ (by decide)) (hf1 _ (by decide)) hM0).2
  simp only [show C.P.level < s.ptn (v2 - 1) by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [if_neg hp] at hd
  apply wp_skip
  have hv2n : v2 < C.P.n := by
    rcases Nat.lt_or_ge v2 C.P.n with h | h
    · exact h
    · exfalso; rw [show v2 = C.P.n by omega] at hp; exact hp hI.last
  -- the division
  have hd0 : DivOK C.P.n v1 v2 ⟨s.lab, v1, v2, v2, s.hits (s.lab v1).toNat, Sparse.RefineSg.infinity⟩ :=
    ⟨rfl, by dsimp only; omega, Nat.le_refl _, Nat.le_refl _, ⟨hI.lab, hI.labI⟩, hw1,
      show InInt (2000000002 : Int) from ii _ (by omega) (by omega)⟩
  obtain ⟨hk1, hk2, hk3⟩ := divScan_ok hn hI.hits hI.last (C.P.n - v2) v2 _ hv2n (Nat.le_refl _) hd0
  generalize hR : Sparse.RefineSg.divScan C.P s.ptn s.hits (C.P.n - v2) v2
    ⟨s.lab, v1, v2, v2, s.hits (s.lab v1).toNat, Sparse.RefineSg.infinity⟩ = R at hd hk1 hk2 hk3
  obtain ⟨r, j⟩ := R
  dsimp only at hd hk1 hk2 hk3
  adv
  refine wp_setE (v := .Vint (ir Sparse.RefineSg.infinity)) rfl ?_
  adv
  refine wp_setE (v := .Vint (ir (v2 : Int))) (by evq [hv2_1]) ?_
  refine wp_setv (v := .Vint (ir (v2 : Int))) (by tget) ?_
  refine wp_setv (v := .Vint (ir (v2 : Int))) (by tget) ?_
  dsimp only
  seq1
  refine wp_divScan (s := { s with longcode := Sparse.RefineSg.mash s.longcode v1 }) (hF.frame (xs := ntIds) ?f2) hD hI0
    hM0 hv2n hd0 ?hj ?hT ?_
  case hj => tget
  case hT => exact ⟨by tget; rw [hfr1 _ (by decide)]; tget, by tget; exact hv2_1, by tget,
      by tget; rw [hfr1 _ (by decide)]; tget, by tget⟩
  case f2 => intro z hz; repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
             exact hf1 z hz
  intro le3 m3 hfr3 hDT hj3 hM3
  rw [hR] at hDT hj3 hM3
  dsimp only at hDT hj3 hM3
  have e1 : r.v1 = v1 := hk1.e1
  have q12 := hk1.v12
  have q23 := hk1.v23
  have q3j := hk1.v3j
  have hf3 : Frame ntIds le le3 := fun z hz => by
    rw [hfr3 z (nmem_sub (by decide) hz)]
    repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
    exact hf1 z hz
  have hlc3 : PTree.get sparse.id.«longcode» le3 =
      some (.Vlong (lr (Sparse.RefineSg.mash s.longcode v1))) := by
    rw [hfr3 _ (by decide)]; tget; rw [hfr1 _ (by decide)]; tget
  have hc1 : Sparse.RefineSg.mash s.longcode v1 < 2 ^ 63 := by have := mash_lt s.longcode v1; omega
  have hc2 : Sparse.RefineSg.mash (Sparse.RefineSg.mash s.longcode v1) r.w1 < 2 ^ 63 := by
    have := mash_lt (Sparse.RefineSg.mash s.longcode v1) r.w1; omega
  dsimp only
  adv
  refine wp_mashI (i := r.w1) hlc3 hc1 (eval_tv hDT.w1) rfl hk1.w1 ?_
  adv
  refine wp_mashI (i := (r.v2 : Int)) (by tget) hc2 (eval_tv (by tget; exact hDT.v2)) rfl
    (ii _ (by omega) (by omega)) ?_
  generalize hLc : Sparse.RefineSg.mash (Sparse.RefineSg.mash (Sparse.RefineSg.mash s.longcode v1) r.w1) r.v2 = Lc
    at hd
  generalize hle4 : PTree.set sparse.id.«longcode» (.Vlong (lr Lc)) (PTree.set sparse.id.«longcode»
    (.Vlong (lr (Sparse.RefineSg.mash (Sparse.RefineSg.mash s.longcode v1) r.w1))) le3) = le4
  have hf4 : Frame ntIds le le4 := by rw [← hle4]; exact Frame.set' (Frame.set' hf3 (by decide) _) (by decide) _
  have hF4 := hF.frame hf4
  have G4 : ∀ z, z ∉ [sparse.id.«longcode»] → PTree.get z le4 = PTree.get z le3 := by
    rw [← hle4]; frm
  have hv1_4 : PTree.get sparse.id.«v1» le4 = some (.Vint (ir (v1 : Int))) :=
    (G4 _ (by decide)).trans (e1 ▸ hDT.v1)
  have hv2_4 : PTree.get sparse.id.«v2» le4 = some (.Vint (ir (r.v2 : Int))) := (G4 _ (by decide)).trans hDT.v2
  have hv3_4 : PTree.get sparse.id.«v3» le4 = some (.Vint (ir (r.v3 : Int))) := (G4 _ (by decide)).trans hDT.v3
  have hj_4 : PTree.get sparse.id.«j» le4 = some (.Vint (ir (j : Int))) := (G4 _ (by decide)).trans hj3
  have hT4 : StT le4 { s with lab := r.lab, longcode := Lc } :=
    ⟨(G4 _ (by decide)).trans ((hfr3 _ (by decide)).trans (by tget; rw [hfr1 _ (by decide)]; tget; exact hT.nactive)),
     (G4 _ (by decide)).trans ((hfr3 _ (by decide)).trans (by tget; rw [hfr1 _ (by decide)]; tget; exact hT.numcells)),
     (G4 _ (by decide)).trans ((hfr3 _ (by decide)).trans (by tget; rw [hfr1 _ (by decide)]; tget; exact hT.mv1)),
     (G4 _ (by decide)).trans ((hfr3 _ (by decide)).trans (by tget; rw [hfr1 _ (by decide)]; tget; exact hT.mv2)),
     by rw [← hle4]; tget⟩
  have hM4 : MemOk C m3 { s with lab := r.lab, longcode := Lc } := hM3.scal s.nactive Lc s.numcells s.mv1 s.mv2
  adv
  apply wp_if_eval
  simp only [Exec.evalExpr, hj_4, hv2_4, typeof, cop]
  rw [ir_eq (ii _ (by omega) (by omega)) (ii _ (by omega) (by omega))]
  by_cases hjv : j = r.v2
  · simp only [show (j : Int) = (r.v2 : Int) by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [if_pos hjv] at hd
    have hd' := Option.some.inj hd
    subst hd'
    apply wp_skip
    exact (hQ le4 m3 hF4 hT4 (hf4 _ (by decide)) (hf4 _ (by decide)) hM4).1
  simp only [show ¬ (j : Int) = (r.v2 : Int) by omega, decide_false, Bool.not_false, ite_true]
  rw [if_neg hjv] at hd
  rw [e1] at hd
  have hlab : LabR C.P r.lab := hk1.lab.1
  have hc0 : CstOK C.P.n s.cst := ⟨hI.cst, hI.cstI⟩
  have hl1' := hlab v1 hv1n
  have hl2' := hlab r.v2 (by omega)
  -- the two cells' starts
  refine wp_seqJ (fun le' m' => le' = le4 ∧ MemOk C m' (if r.v2 = v1 + 1 then
      { s with lab := r.lab, longcode := Lc, cst := Sparse.RefineSg.upd s.cst (r.lab v1).toNat C.P.n }
      else { s with lab := r.lab, longcode := Lc })) ?_ ?_
  · refine wp_cstIfN (s := { s with lab := r.lab, longcode := Lc }) hF4 hM4 hD hlab (va := r.v2) (vb := v1) hv1n
      (by omega) hv2_4 hv1_4 ?_
    intro m' hm'
    exact ⟨rfl, rfl, rfl, hm'⟩
  rintro le5 m5 ⟨h45, hM5⟩
  rw [h45]
  refine wp_seqJ (fun le' m' => ∃ c2 : Nat → Int, CstOK C.P.n c2 ∧ MemOk C m' { s with lab := r.lab, longcode := Lc, cst := c2 } ∧
      Frame [sparse.id.«k»] le4 le' ∧
      (if j = r.v3 then Sparse.RefineSg.pushSmaller C.P v1 r.v2 r.v3
          { s with lab := r.lab, longcode := Lc, cst := c2, numcells := Sparse.RefineSg.i32 (s.numcells + 1), ptn := Sparse.RefineSg.upd s.ptn (r.v2 - 1) C.P.level }
        else Sparse.RefineSg.extra C.P v1 r.v2 r.v3 j
          { s with lab := r.lab, longcode := Lc, cst := c2, numcells := Sparse.RefineSg.i32 (s.numcells + 1), ptn := Sparse.RefineSg.upd s.ptn (r.v2 - 1) C.P.level }) = some s') ?_ ?_
  · adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hv3_4, hv2_4, typeof, cop, ir_add]
    rw [ir_eq (a := (r.v3 : Int)) (b := (r.v2 : Int) + 1) (ii _ (by omega) (by omega)) (ii _ (by omega) (by omega))]
    by_cases h32 : r.v3 = r.v2 + 1
    · simp only [show (r.v3 : Int) = (r.v2 : Int) + 1 by omega, decide_true, ite_true]
      adv
      by_cases h21 : r.v2 = v1 + 1
      · rw [if_pos h21] at hM5
        refine wp_cstLab (s := { s with lab := r.lab, longcode := Lc, cst := Sparse.RefineSg.upd s.cst (r.lab v1).toNat C.P.n }) hF4 hM5 hD hlab (c := r.v2) (by omega)
          (eval_tv hv2_4) rfl (eval_tv hF4.n) rfl ?_
        intro m6 hM6
        refine ⟨rfl, rfl, _, (hc0.upd hn _ (by omega) (by omega)).upd hn _ (by omega) (by omega), hM6,
          Frame.refl _ _, ?_⟩
        rw [if_pos h21, if_pos h32] at hd
        exact hd
      · rw [if_neg h21] at hM5
        refine wp_cstLab (s := { s with lab := r.lab, longcode := Lc }) hF4 hM5 hD hlab (c := r.v2) (by omega)
          (eval_tv hv2_4) rfl (eval_tv hF4.n) rfl ?_
        intro m6 hM6
        refine ⟨rfl, rfl, _, hc0.upd hn _ (by omega) (by omega), hM6, Frame.refl _ _, ?_⟩
        rw [if_neg h21, if_pos h32] at hd
        exact hd
    · simp only [show ¬ (r.v3 : Int) = (r.v2 : Int) + 1 by omega, decide_false, Bool.false_eq_true, ite_false]
      adv
      refine wp_setv (v := .Vint (ir (r.v2 : Int))) hv2_4 ?_
      have hF5 : Fix C (PTree.set sparse.id.«k» (.Vint (ir (r.v2 : Int))) le4) := hF4.st
      have hk5 : Frame [sparse.id.«k»] le4 (PTree.set sparse.id.«k» (.Vint (ir (r.v2 : Int))) le4) :=
        Frame.set' (Frame.refl _ _) (by decide) _
      by_cases h21 : r.v2 = v1 + 1
      · rw [if_pos h21] at hM5
        refine wp_cstLoop (s := { s with lab := r.lab, longcode := Lc, cst := Sparse.RefineSg.upd s.cst (r.lab v1).toNat C.P.n }) hF5 hM5 hD hlab q23 (by omega)
          (by tget) (by tget; exact hv2_4) (by tget; exact hv3_4) ?_
        intro le6 m6 hfr6 hM6
        refine ⟨rfl, rfl, _, cst_setRun hn _ (by omega) _ _ (hc0.upd hn _ (by omega) (by omega)), hM6,
          hk5.trans hfr6, ?_⟩
        rw [if_pos h21, if_neg h32] at hd
        exact hd
      · rw [if_neg h21] at hM5
        refine wp_cstLoop (s := { s with lab := r.lab, longcode := Lc }) hF5 hM5 hD hlab q23 (by omega)
          (by tget) (by tget; exact hv2_4) (by tget; exact hv3_4) ?_
        intro le6 m6 hfr6 hM6
        refine ⟨rfl, rfl, _, cst_setRun hn _ (by omega) _ _ hc0, hM6, hk5.trans hfr6, ?_⟩
        rw [if_neg h21, if_neg h32] at hd
        exact hd
  rintro le6 m6 ⟨c2, hc2, hM6, hfr6, hd2⟩
  have G6 : ∀ z, z ∉ [sparse.id.«k»] → z ∉ [sparse.id.«longcode»] → PTree.get z le6 = PTree.get z le3 :=
    fun z h1 h2 => (hfr6 z h1).trans (G4 z h2)
  have hf6 : Frame ntIds le le6 := fun z hz => (hfr6 z (nmem_sub (by decide) hz)).trans (hf4 z hz)
  have hnc6 : PTree.get sparse.id.«numcells» le6 = some (.Vint (ir s.numcells)) :=
    (hfr6 _ (by decide)).trans hT4.numcells
  -- the new cell's end
  adv
  refine wp_inc hnc6 ?_
  generalize hle7 : PTree.set sparse.id.«numcells» (.Vint (ir (s.numcells + 1))) le6 = le7
  have hf7 : Frame ntIds le le7 := by rw [← hle7]; exact Frame.set' hf6 (by decide) _
  have hF7 := hF.frame hf7
  have G7 : ∀ z, z ∉ [sparse.id.«numcells»] → z ∉ [sparse.id.«k»] → PTree.get z le7 = PTree.get z le4 := by
    intro z h1 h2; rw [← hle7, temps_gso (h := fun e => h1 (by subst e; simp))]; exact hfr6 z h2
  have hv1_7 := (G7 _ (by decide) (by decide)).trans hv1_4
  have hv2_7 := (G7 _ (by decide) (by decide)).trans hv2_4
  have hv3_7 := (G7 _ (by decide) (by decide)).trans hv3_4
  have hj_7 := (G7 _ (by decide) (by decide)).trans hj_4
  adv
  refine wp_ptnStore hF7 hM6 hD (c := r.v2 - 1) (by omega) (eval_sub1 (by omega) hv2_7) rfl (eval_tv hF7.level) rfl ?_
  intro m7 hM7
  have hM7' : MemOk C m7 { s with lab := r.lab, longcode := Lc, cst := c2, numcells := Sparse.RefineSg.i32 (s.numcells + 1), ptn := Sparse.RefineSg.upd s.ptn (r.v2 - 1) C.P.level } :=
    hM7.scal s.nactive Lc (Sparse.RefineSg.i32 (s.numcells + 1)) s.mv1 s.mv2
  have hT7 : StT le7 { s with lab := r.lab, longcode := Lc, cst := c2, numcells := Sparse.RefineSg.i32 (s.numcells + 1), ptn := Sparse.RefineSg.upd s.ptn (r.v2 - 1) C.P.level } :=
    ⟨(G7 _ (by decide) (by decide)).trans hT4.nactive, by rw [← hle7]; tget; rw [ir_i32],
      (G7 _ (by decide) (by decide)).trans hT4.mv1, (G7 _ (by decide) (by decide)).trans hT4.mv2,
      (G7 _ (by decide) (by decide)).trans hT4.longcode⟩
  have hI7 : Inv C.P { s with lab := r.lab, longcode := Lc, cst := c2, numcells := Sparse.RefineSg.i32 (s.numcells + 1), ptn := Sparse.RefineSg.upd s.ptn (r.v2 - 1) C.P.level } :=
    Inv.of_eqs hD hI (r.v2 - 1) hk1.lab hc2 rfl (by show InInt (Sparse.RefineSg.i32 _); unfold Sparse.RefineSg.i32; omega)
      (by show Lc < 2 ^ 63; rw [← hLc]; have := mash_lt (Sparse.RefineSg.mash (Sparse.RefineSg.mash s.longcode v1) r.w1) r.v2; omega)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  adv
  apply wp_if_eval
  simp only [Exec.evalExpr, hj_7, hv3_7, typeof, cop]
  rw [ir_eq (ii _ (by omega) (by omega)) (ii _ (by omega) (by omega))]
  by_cases hj3' : j = r.v3
  · simp only [show (j : Int) = (r.v3 : Int) by omega, decide_true, ite_true]
    rw [if_pos hj3'] at hd2
    refine wp_push' hF7 hM7' hD (v1 := v1) (v2 := r.v2) (v3 := r.v3) (by omega) (by omega) (by omega)
      hv1_7 hv2_7 hv3_7 hT7.nactive hd2 ?_
    intro le8 m8 hfr8 hna8 heq8 hM8
    have hf8 : Frame ntIds le le8 := hf7.trans (Frame.sub hfr8)
    refine (hQ le8 m8 (hF.frame hf8) ⟨hna8, ?_, ?_, ?_, ?_⟩ (hf8 _ (by decide)) (hf8 _ (by decide)) hM8).1
    · rw [hfr8 _ (by decide), heq8.1]; exact hT7.numcells
    · rw [hfr8 _ (by decide), heq8.2.1]; exact hT7.mv1
    · rw [hfr8 _ (by decide), heq8.2.2.1]; exact hT7.mv2
    · rw [hfr8 _ (by decide), heq8.2.2.2]; exact hT7.longcode
  · simp only [show ¬ (j : Int) = (r.v3 : Int) by omega, decide_false, Bool.false_eq_true, ite_false]
    rw [if_neg hj3'] at hd2
    refine wp_extra hF7 hM7' hD hT7 hI7 (v1 := v1) (v2 := r.v2) (v3 := r.v3) (j := j) (by omega) q23 (by omega)
      hk3 hv1_7 hv2_7 hv3_7 hj_7 hd2 ?_
    intro le8 m8 hfr8 hT8 hM8
    have hf8 : Frame ntIds le le8 := hf7.trans (Frame.sub hfr8)
    exact (hQ le8 m8 (hF.frame hf8) hT8 (hf8 _ (by decide)) (hf8 _ (by decide)) hM8).1

end NautyVerified.Proofs.RefineSg
