import NautyVerified.Proofs.Sparse.RefineSg.C.NtSortLoop
import NautyVerified.Proofs.Sparse.RefineSg.C.TrivCell

/-!
# The extra fragments of a nontrivial division

`wp_extra`: `extraS` (sort the extra fragments, queue `v2`, the extra fragments' loop, the
biggest fragment's fix-up) against the model's `extra`.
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

/-- A sequence whose first statement ends normally in `R`. -/
theorem wp_seqJ {f : function} {Q : Post} {le : temp_env} {m : mem} {s1 s2 : statement}
    (R : temp_env → mem → Prop)
    (h1 : Wp xi sge f s1 ⟨fun t e le' m' => t = E0 ∧ e = empty_env ∧ R le' m', Q.brk, Q.cont, Q.ret⟩ empty_env le m)
    (h2 : ∀ le' m', R le' m' → Wp xi sge f s2 Q empty_env le' m') :
    Wp xi sge f (.Ssequence s1 s2) Q empty_env le m := by
  apply wp_seq
  refine wp_conseq (h := h1) ?_ ?_ ?_ ?_
  · rintro t e le' m' ⟨rfl, rfl, h⟩
    exact h2 le' m' h
  · intro t e le' m' h; exact h
  · intro t e le' m' h; exact h
  · intro t v m' h; exact h

theorem StT.code {le : temp_env} {s : St} (h : StT le s) (l : Nat) :
    StT (PTree.set sparse.id.«longcode» (.Vlong (lr l)) le) { s with longcode := l } :=
  ⟨by tget; exact h.nactive, by tget; exact h.numcells, by tget; exact h.mv1, by tget; exact h.mv2, by tget⟩

theorem StT.na {le : temp_env} {s : St} (h : StT le s) (k : Nat) :
    StT (PTree.set sparse.id.«nactive» (.Vint (ir (k : Int))) le) { s with nactive := k } :=
  ⟨by tget, by tget; exact h.numcells, by tget; exact h.mv1, by tget; exact h.mv2, by tget; exact h.longcode⟩

theorem StT.eq {le : temp_env} {s t : St} (h : StT le s) (e1 : t.nactive = s.nactive)
    (e2 : t.numcells = s.numcells) (e3 : t.mv1 = s.mv1) (e4 : t.mv2 = s.mv2) (e5 : t.longcode = s.longcode) :
    StT le t :=
  ⟨e1 ▸ h.nactive, e2 ▸ h.numcells, e3 ▸ h.mv1, e4 ▸ h.mv2, e5 ▸ h.longcode⟩

/-- The temporaries `extraS` writes. -/
abbrev exIds : List ident :=
  [sparse.id.«longcode», sparse.id.«top», idOf 743, sparse.id.«nactive», sparse.id.«bigpos»,
   sparse.id.«bigsize», sparse.id.«k», idOf 746] ++ soIds ++ frIds

theorem wp_extra {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    {v1 v2 v3 j : Nat} (h12 : v1 < v2) (h23 : v2 ≤ v3) (h3j : v3 < j) (hjn : j ≤ C.P.n)
    (hv1t : PTree.get sparse.id.«v1» le = some (.Vint (ir (v1 : Int))))
    (hv2t : PTree.get sparse.id.«v2» le = some (.Vint (ir (v2 : Int))))
    (hv3t : PTree.get sparse.id.«v3» le = some (.Vint (ir (v3 : Int))))
    (hjt : PTree.get sparse.id.«j» le = some (.Vint (ir (j : Int))))
    {s' : St} (hr : Sparse.RefineSg.extra C.P v1 v2 v3 j s = some s')
    (hQ : ∀ le' m', Frame exIds le le' → StT le' s' → MemOk C m' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f extraS Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have ii : ∀ a : Int, -2147483648 ≤ a → a < 2147483648 → InInt a := fun _ h1 h2 => ⟨h1, h2⟩
  unfold Sparse.RefineSg.extra at hr
  dsimp only at hr
  split at hr
  · cases hr
  rename_i lab stk hsi
  obtain ⟨g1, g2⟩ := sortIndirect_ok hn s.hits ⟨hI.lab, hI.labI⟩ hI.stk (by omega : v3 + (j - v3) ≤ C.P.n) hsi
  split at hr
  · cases hr
  rename_i s2 hs2
  generalize hB : (if v2 - v1 ≥ v3 - v2 then ((-1 : Int), ((v2 - v1 : Nat) : Int), s2) else
    (((s2.nactive : Int) - 1), ((v3 - v2 : Nat) : Int),
      { s2 with longcode := Sparse.RefineSg.mash s2.longcode ((v3 - v2 : Nat) : Int) })) = B at hr
  obtain ⟨i2, e2, -⟩ := (((hI.wMash v3).wLab g1).wStk g2).enq hn (by omega) hs2
  -- the code and the stack
  adv
  refine wp_mashI (i := (v3 : Int)) hT.longcode hI.code (eval_tv hv3t) rfl (ii _ (by omega) (by omega)) ?_
  adv
  refine wp_setE (v := .Vint (ir ((0 : Nat) : Int))) rfl ?_
  have hM1 : MemOk C m { s with longcode := Sparse.RefineSg.mash s.longcode v3 } :=
    hM.scal s.nactive _ s.numcells s.mv1 s.mv2
  have hT1 := hT.code (Sparse.RefineSg.mash s.longcode v3)
  have hI1 := hI.wMash (v3 : Int)
  have hS00 : StkOK C.P.n s.stk 0 := ⟨fun t h => absurd h (by omega), hI.stk⟩
  try dsimp only
  refine wp_seqJ (fun le2 m2 => ∃ (stk0 : Nat → Int) (t0 g : Nat), StkOK C.P.n stk0 t0 ∧ t0 ≤ 40 ∧
      Sparse.RefineSg.sortLoop s.hits g (s.lab, stk0, t0) = some (lab, stk) ∧
      PTree.get sparse.id.«top» le2 = some (.Vint (ir (t0 : Int))) ∧
      MemOk C m2 { s with longcode := Sparse.RefineSg.mash s.longcode v3, stk := stk0 } ∧
      Frame [sparse.id.«longcode», sparse.id.«top»] le le2 ∧
      StT le2 { s with longcode := Sparse.RefineSg.mash s.longcode v3 }) ?_ ?_
  · unfold Sparse.RefineSg.sortIndirect at hsi
    adv
    refine wp_ifgt ((j : Int) - v3) 1 (by evq [hjt, hv3t]) rfl rfl rfl (ii _ (by omega) (by omega)) (by decide)
      (fun h => ?_) (fun h => ?_)
    · rw [if_pos (show j - v3 > 1 by omega)] at hsi
      adv
      refine wp_stkStore (s := { s with longcode := Sparse.RefineSg.mash s.longcode v3 }) hF.st.st hM1 (c := 0)
        (by decide) rfl rfl (by evq [hv3t]) rfl ?_
      intro m3 hM3
      adv
      refine wp_stkStore hF.st.st hM3 (c := 1) (by decide) rfl rfl (x := ((j - v3 : Nat) : Int))
        (by evq [hv3t, hjt]) rfl ?_
      intro m4 hM4
      adv
      refine wp_setE (v := .Vint (ir ((1 : Nat) : Int))) rfl ?_
      exact ⟨rfl, rfl, _, 1, _, StkOK.push hn (top := 0) hS00 (off := v3) (len := ((j - v3 : Nat) : Int))
        (by omega) (by omega) (by omega), by omega, hsi, by tget, hM4,
        Frame.set' (Frame.set' (Frame.set' (Frame.refl _ _) (by decide) _) (by decide) _) (by decide) _,
        hT1.frame (xs := [sparse.id.«top»]) (by frm)⟩
    · rw [if_neg (show ¬ j - v3 > 1 by omega)] at hsi
      apply wp_skip
      exact ⟨rfl, rfl, s.stk, 0, 0, hS00, by omega, by rw [← hsi]; simp [Sparse.RefineSg.sortLoop], by tget,
        hM1, Frame.set' (Frame.set' (Frame.refl _ _) (by decide) _) (by decide) _,
        hT1.frame (xs := [sparse.id.«top»]) (by frm)⟩
  rintro le2 m2 ⟨stk0, t0, g, hS0, ht0, hsl, htop2, hM2, hfr2, hT2⟩
  seq1
  refine wp_sortLoop (s := { s with longcode := Sparse.RefineSg.mash s.longcode v3 }) (hF.frame hfr2) hD hI1 hM2
    ⟨hI.lab, hI.labI⟩ hS0 ht0 htop2 hsl ?_
  intro le3 m3 hfr3 hM3
  dsimp only
  have g3 : ∀ z, z ∉ soIds → z ∉ [sparse.id.«longcode», sparse.id.«top»] → PTree.get z le3 = PTree.get z le :=
    fun z h1 h2 => (hfr3 z h1).trans (hfr2 z h2)
  have hfr3' : Frame ([sparse.id.«longcode», sparse.id.«top»] ++ soIds) le le3 := fun z hz =>
    g3 z (fun h => hz (List.mem_append.2 (Or.inr h))) (fun h => hz (List.mem_append.2 (Or.inl h)))
  have hF3 := hF.frame hfr3'
  have hT3 := hT2.frame hfr3
  have hv1_3 := (g3 _ (by decide) (by decide)).trans hv1t
  have hv2_3 := (g3 _ (by decide) (by decide)).trans hv2t
  have hv3_3 := (g3 _ (by decide) (by decide)).trans hv3t
  have hj_3 := (g3 _ (by decide) (by decide)).trans hjt
  -- queue v2
  have hs2' := hs2
  unfold Sparse.RefineSg.enqueue at hs2'
  split at hs2'
  rotate_left; · cases hs2'
  rename_i hna
  simp only [Option.some.injEq] at hs2'
  have hna2 : s2.nactive = s.nactive + 1 := by rw [← hs2']
  seq1
  refine wp_actPush (s := { s with longcode := Sparse.RefineSg.mash s.longcode v3, lab := lab, stk := stk })
    hF3 hM3 hD (y := sparse.id.«v2») (t := idOf 743) (x := v2) hv2_3 (by decide) (by decide) (by decide)
    (by decide) hna hT3.nactive ?_
  intro m4 hM4
  dsimp only
  generalize hle4 : PTree.set sparse.id.«nactive» (.Vint (ir ((s.nactive : Int) + 1)))
    (PTree.set (idOf 743) (.Vint (ir (s.nactive : Int))) le3) = le4
  have hf4 : Frame [idOf 743, sparse.id.«nactive»] le3 le4 := by rw [← hle4]; frm
  have hF4 : Fix C le4 := hF3.frame hf4
  have hv2_4 : PTree.get sparse.id.«v2» le4 = some (.Vint (ir (v2 : Int))) := by rw [← hle4]; tget; exact hv2_3
  seq1
  adv
  refine wp_addA hF4 hM4 hD (x := v2) (by omega) hv2_4 ?_
  intro m5 hM5
  have hM5' : MemOk C m5 s2 := by rw [← hs2']; exact hM5
  have hT4 : StT le4 s2 := by
    rw [← hs2', ← hle4]
    exact ⟨by tget; exact ir_congr (by omega), by tget; exact hT3.numcells, by tget; exact hT3.mv1,
      by tget; exact hT3.mv2, by tget; exact hT3.longcode⟩
  have hv1_4 : PTree.get sparse.id.«v1» le4 = some (.Vint (ir (v1 : Int))) := by rw [← hle4]; tget; exact hv1_3
  have hv3_4 : PTree.get sparse.id.«v3» le4 = some (.Vint (ir (v3 : Int))) := by rw [← hle4]; tget; exact hv3_3
  have hj_4 : PTree.get sparse.id.«j» le4 = some (.Vint (ir (j : Int))) := by rw [← hle4]; tget; exact hj_3
  have hBi : Inv C.P B.2.2 ∧ -1 ≤ B.1 ∧ B.1 < B.2.2.nactive ∧ InInt B.2.1 ∧ B.2.2.hcl = s2.hcl := by
    rw [← hB]; split
    · dsimp only; exact ⟨i2, by omega, by omega, ii _ (by omega) (by omega), rfl⟩
    · dsimp only; exact ⟨i2.wMash _, by omega, by omega, ii _ (by omega) (by omega), rfl⟩
  dsimp only
  refine wp_seqJ (fun le6 m6 => PTree.get sparse.id.«bigpos» le6 = some (.Vint (ir B.1)) ∧
      PTree.get sparse.id.«bigsize» le6 = some (.Vint (ir B.2.1)) ∧ StT le6 B.2.2 ∧ MemOk C m6 B.2.2 ∧
      Frame [sparse.id.«bigpos», sparse.id.«bigsize», sparse.id.«longcode»] le4 le6) ?_ ?_
  · adv
    apply wp_if_eval
    ev [hv1_4, hv2_4, hv3_4]
    rw [ir_lt (a := (v2 : Int) - v1) (b := (v3 : Int) - v2) (ii _ (by omega) (by omega)) (ii _ (by omega) (by omega))]
    by_cases hc : v2 - v1 ≥ v3 - v2
    · simp only [show ¬ ((v2 : Int) - v1 < (v3 : Int) - v2) by omega, decide_false, Bool.not_false, ite_true]
      rw [if_pos hc] at hB
      subst hB
      adv
      refine wp_setE (v := .Vint (ir (-1))) rfl ?_
      adv
      refine wp_setE (v := .Vint (ir ((v2 - v1 : Nat) : Int))) (by evq [hv1_4, hv2_4]) ?_
      exact ⟨rfl, rfl, by tget, by tget, hT4.frame (xs := [sparse.id.«bigpos», sparse.id.«bigsize»]) (by frm),
        hM5', Frame.set' (Frame.set' (Frame.refl _ _) (by decide) _) (by decide) _⟩
    · simp only [show ((v2 : Int) - v1 < (v3 : Int) - v2) by omega, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false]
      rw [if_neg hc] at hB
      subst hB
      adv
      refine wp_setE (v := .Vint (ir ((s2.nactive : Int) - 1))) (by evq [hT4.nactive]) ?_
      adv
      refine wp_setE (v := .Vint (ir ((v3 - v2 : Nat) : Int))) (by evq [hv3_4, hv2_4]) ?_
      adv
      refine wp_mashI (i := ((v3 - v2 : Nat) : Int)) (by tget; exact hT4.longcode) i2.code (eval_tv (by tget)) rfl
        (ii _ (by omega) (by omega)) ?_
      exact ⟨rfl, rfl, by tget, by tget,
        (hT4.frame (xs := [sparse.id.«bigpos», sparse.id.«bigsize»]) (by frm)).code _,
        hM5'.scal s2.nactive _ s2.numcells s2.mv1 s2.mv2,
        Frame.set' (Frame.set' (Frame.set' (Frame.refl _ _) (by decide) _) (by decide) _) (by decide) _⟩
  rintro le6 m6 ⟨hbp6, hbs6, hT6, hM6, hfr6⟩
  have hF6 := hF4.frame hfr6
  have hj_6 : PTree.get sparse.id.«j» le6 = some (.Vint (ir (j : Int))) := (hfr6 _ (by decide)).trans hj_4
  -- the extra fragments
  split at hr
  · cases hr
  rename_i s4 k4 bs4 bp4 hfrg
  adv
  refine wp_setE (v := .Vint (ir ((v3 - 1 : Nat) : Int))) (by evq [(hfr6 _ (by decide)).trans hv3_4]) ?_
  refine wp_frags (s := B.2.2) hF6.st hM6 hD hBi.1 (hT6.frame (xs := [sparse.id.«k»]) (by frm)) (j := j) (k0 := v3 - 1)
    (g0 := j - v3) (by omega) hjn (by omega) (by omega) hBi.2.2.2.1 ⟨hBi.2.1, hBi.2.2.1⟩ (by tget) (by tget; exact hj_6)
    (by tget; exact hbs6) (by tget; exact hbp6) hfrg ?_
  intro le7 m7 hfr7 hT7 hbp7 hbpl hbpu hM7 hI7
  dsimp only at hT7 hbp7 hbpl hbpu hM7 hI7
  have hfx : Frame exIds le le7 :=
    (Frame.sub hfr3').trans ((Frame.sub hf4).trans ((Frame.sub hfr6).trans
      ((Frame.sub (Frame.set' (Frame.refl [sparse.id.«k»] le6) (by decide) (.Vint (ir ((v3 - 1 : Nat) : Int))))).trans
        (Frame.sub hfr7))))
  have hF7 := hF.frame hfx
  have hv1_7 : PTree.get sparse.id.«v1» le7 = some (.Vint (ir (v1 : Int))) := (hfx _ (by decide)).trans hv1t
  have hm : C.P.m < 2147483648 := by have := hD.m_lt; omega
  have hna7 := hI7.nact
  -- the biggest fragment's fix-up
  dsimp only
  adv
  apply wp_if_eval
  ev [hbp7]
  rw [ir_lt (a := bp4) (b := 0) (ii _ (by omega) (by omega)) (by decide)]
  by_cases hb0 : 0 ≤ bp4
  · simp only [show ¬ bp4 < 0 by omega, decide_false, Bool.not_false, ite_true]
    adv
    refine wp_setE (eval_notIsA hF7 hM7 hD (c := v1) (by omega) hv1_7) ?_
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool]
    cases hie : Sparse.RefineSg.isElt s4.active v1
    · simp only [Bool.not_false, ite_true]
      rw [if_pos ⟨hb0, by rw [hie]; rfl⟩] at hr
      have hr' := Option.some.inj hr
      subst hr'
      have hF8 : Fix C (PTree.set (idOf 746) (Val.of_bool true) le7) := hF7.st
      have hfx8 : Frame exIds le (PTree.set (idOf 746) (Val.of_bool true) le7) := Frame.set' hfx (by decide) _
      have hbn : bp4.toNat < s4.nactive := by omega
      have hact := hI7.act _ hbn
      have hbt : PTree.get sparse.id.«bigpos» (PTree.set (idOf 746) (Val.of_bool true) le7) =
          some (.Vint (ir ((bp4.toNat : Nat) : Int))) := by
        tget; rw [hbp7]; exact ir_congr (by omega)
      have hc : (s4.act bp4.toNat).toNat < C.P.n := by omega
      have hv1_8 : PTree.get sparse.id.«v1» (PTree.set (idOf 746) (Val.of_bool true) le7) =
          some (.Vint (ir (v1 : Int))) := by tget; exact hv1_7
      have hc64 : (s4.act bp4.toNat).toNat / 64 < C.P.m := by have := hD.n_le; omega
      have ha : ∀ mm, MemOk C mm s4 → Exec.evalExpr sge empty_env (PTree.set (idOf 746) (Val.of_bool true) le7) mm
          (ix sparse.id.«act» (tv sparse.id.«bigpos»)) = some (.Vint (ir (((s4.act bp4.toNat).toNat : Nat) : Int))) := by
        intro mm hmm
        rw [eval_ix hmm.aq hn hF8.aq (c := bp4.toNat) (by omega) (eval_tv hbt) rfl]
        simp only [RefineCells.I32]
        exact ir_congr (by omega)
      adv
      refine wp_storeA hM7.as hm hF8.as hc64 (by omega) (ha m7 hM7) rfl
        (eval_andnA hM7.as hm hF8.as hc64 (by omega) (ha m7 hM7) rfl) rfl ?_
      intro m8 hst8 harr8
      have hM8 := hM7.setAs hc64 hst8 harr8
      dsimp only
      adv
      refine wp_addA hF8 hM8 hD (x := v1) (by omega) hv1_8 ?_
      intro m9 hM9
      adv
      refine wp_storeI hM9.aq hn hF8.aq (c := bp4.toNat) (by omega) (eval_tv hbt) rfl (x := (v1 : Int))
        (eval_tv hv1_8) rfl ?_
      intro m10 hst10 harr10
      exact hQ _ _ hfx8 ((hT7.frame (xs := [idOf 746]) (le' := PTree.set (idOf 746) (Val.of_bool true) le7) (by frm)).eq rfl rfl rfl rfl rfl) (hM9.setAq (by omega) hst10 harr10)
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [if_neg (by rw [hie]; simp)] at hr
      have hr' := Option.some.inj hr
      subst hr'
      apply wp_skip
      exact hQ _ _ (Frame.set' hfx (by decide) _) (hT7.frame (xs := [idOf 746]) (by frm)) hM7
  · simp only [show bp4 < 0 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [if_neg (by omega)] at hr
    have hr' := Option.some.inj hr
    subst hr'
    refine wp_setE (v := .Vint (ir 0)) rfl ?_
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
    apply wp_skip
    exact hQ _ _ (Frame.set' hfx (by decide) _) (hT7.frame (xs := [idOf 746]) (by frm)) hM7

end NautyVerified.Proofs.RefineSg
