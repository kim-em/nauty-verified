import NautyVerified.Proofs.Sparse.RefineSg.C.Row
import NautyVerified.Proofs.Sparse.RefineSg.C.Marks

/-!
# The trivial hit pass

`wp_trivHitsLoop`: `for (; di > 0; --di) { j = *ep++; vm2[j] = mv2; k = cst[j];
if (k != n && vm1[k] != mv1) { vm1[k] = mv1; hcl[hitcells++] = k; } }` runs `trivHits`.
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

theorem Inv.setVm1 {P : Par} {s : St} (h : Inv P s) (c : Nat) {x : Int} (h0 : -32768 ≤ x)
    (h1 : x ≤ 32767) : Inv P { s with vm1 := Sparse.RefineSg.upd s.vm1 c x } := by
  refine { h with vm1 := fun i => ?_ }
  show -32768 ≤ Sparse.RefineSg.upd s.vm1 c x i ∧ Sparse.RefineSg.upd s.vm1 c x i ≤ 32767
  simp only [Sparse.RefineSg.upd]; split
  · exact ⟨h0, h1⟩
  · exact h.vm1 i

theorem Inv.setVm2 {P : Par} {s : St} (h : Inv P s) (c : Nat) {x : Int} (h0 : -32768 ≤ x)
    (h1 : x ≤ 32767) : Inv P { s with vm2 := Sparse.RefineSg.upd s.vm2 c x } := by
  refine { h with vm2 := fun i => ?_ }
  show -32768 ≤ Sparse.RefineSg.upd s.vm2 c x i ∧ Sparse.RefineSg.upd s.vm2 c x i ≤ 32767
  simp only [Sparse.RefineSg.upd]; split
  · exact ⟨h0, h1⟩
  · exact h.vm2 i

theorem Inv.setHcl {P : Par} {s : St} (h : Inv P s) (c : Nat) {x : Int} (hx : InInt x) :
    Inv P { s with hcl := Sparse.RefineSg.upd s.hcl c x } := by
  refine { h with hcl := fun i => ?_ }
  show InInt (Sparse.RefineSg.upd s.hcl c x i)
  simp only [Sparse.RefineSg.upd]; split
  · exact hx
  · exact h.hcl i

abbrev thIds : List ident :=
  [sparse.id.«di», sparse.id.«j», sparse.id.«ep», sparse.id.«k», idOf 711, sparse.id.«hitcells»]

theorem wp_trivHitsLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) (hM : MemOk C m s) (hI : Inv C.P s)
    {k p hc : Nat} (hk31 : k < 2147483648) (hpk : p + k ≤ C.P.elen)
    (hrow : ∀ q < k, 0 ≤ C.P.e (p + q) ∧ C.P.e (p + q) < C.P.n) (hcn : hc ≤ C.P.n)
    (hdi : PTree.get sparse.id.«di» le = some (.Vint (ir k)))
    (hep : PTree.get sparse.id.«ep» le = some (.Vptr C.be (epOf C.oe p)))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc)))
    (hmv1 : PTree.get sparse.id.«mv1» le = some (.Vint (ir s.mv1)))
    (hmv2 : PTree.get sparse.id.«mv2» le = some (.Vint (ir s.mv2)))
    {r : St × Nat} (hr : Sparse.RefineSg.trivHits C.P k p (s, hc) = some r)
    (hQ : ∀ le' m', Frame thIds le le' →
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir r.2)) → MemOk C m' r.1 →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f trivHitsLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hmv := hI.mv1
  have hmw := hI.mv2
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (k p hc : Nat) (s' : St), w = k ∧ k < 2147483648 ∧ p + k ≤ C.P.elen ∧
      (∀ q < k, 0 ≤ C.P.e (p + q) ∧ C.P.e (p + q) < C.P.n) ∧ hc ≤ C.P.n ∧
      s'.mv1 = s.mv1 ∧ s'.mv2 = s.mv2 ∧ Inv C.P s' ∧
      Sparse.RefineSg.trivHits C.P k p (s', hc) = some r ∧
      PTree.get sparse.id.«di» le' = some (.Vint (ir k)) ∧
      PTree.get sparse.id.«ep» le' = some (.Vptr C.be (epOf C.oe p)) ∧
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) ∧
      MemOk C m' s' ∧ Frame thIds le le'
  let J := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (k p hc : Nat) (s' : St), w = k + 1 ∧ k + 1 < 2147483648 ∧ p + k ≤ C.P.elen ∧
      (∀ q < k, 0 ≤ C.P.e (p + q) ∧ C.P.e (p + q) < C.P.n) ∧ hc ≤ C.P.n ∧
      s'.mv1 = s.mv1 ∧ s'.mv2 = s.mv2 ∧ Inv C.P s' ∧
      Sparse.RefineSg.trivHits C.P k p (s', hc) = some r ∧
      PTree.get sparse.id.«di» le' = some (.Vint (ir ((k + 1 : Nat) : Int))) ∧
      PTree.get sparse.id.«ep» le' = some (.Vptr C.be (epOf C.oe p)) ∧
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) ∧
      MemOk C m' s' ∧ Frame thIds le le'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := k)
    ⟨rfl, rfl, k, p, hc, s, rfl, hk31, hpk, hrow, hcn, rfl, rfl, hI, hr, hdi, hep, hhc, hM, Frame.refl _ _⟩
  · rintro w t e' le' m' ⟨rfl, rfl, k, p, hc, s', hw, hk31, hpk, hrow, hcn, hs1, hs2, hI', hrun, hdi', hep',
      hhc', hM', hfr⟩
    subst w
    have hF' := hF.frame hfr
    have hmv1' : PTree.get sparse.id.«mv1» le' = some (.Vint (ir s'.mv1)) := by
      rw [hfr _ (by decide), hmv1, hs1]
    have hmv2' : PTree.get sparse.id.«mv2» le' = some (.Vint (ir s'.mv2)) := by
      rw [hfr _ (by decide), hmv2, hs2]
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hdi', typeof, cop]
    rw [ir_lt (a := 0) (b := (k : Int)) ⟨by decide, by decide⟩ ⟨by omega, by omega⟩]
    by_cases hk : 0 < k
    · simp only [show (0 : Int) < k by omega, decide_true, ite_true]
      apply wp_skip
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hrw := hrow 0 (by omega)
      simp only [Nat.add_zero] at hrw
      have hj : (((C.P.e p).toNat : Nat) : Int) = C.P.e p := Int.toNat_of_nonneg hrw.1
      have hjn : (C.P.e p).toNat < C.P.n := by omega
      have hrow' : ∀ q < k, 0 ≤ C.P.e (p + 1 + q) ∧ C.P.e (p + 1 + q) < C.P.n := fun q hq => by
        have := hrow (q + 1) (by omega); rwa [show p + (q + 1) = p + 1 + q by omega] at this
      simp only [Sparse.RefineSg.trivHits] at hrun
      adv
      apply wp_set_eval
      rw [eval_ep hM' (by omega) hep']
      adv
      apply wp_set_eval
      rw [eval_epInc (by tget; exact hep')]
      adv
      refine wp_sxStore hM'.vm2 (by tget; exact hF'.vm2) (c := (C.P.e p).toNat)
        (by have := hD.vm2; omega) (by omega) (by tget; rw [hj]) (x := s'.mv2) (by omega) (by omega)
        (by simp only [Exec.evalExpr]; tget; exact hmv2') rfl ?_
      intro m1 hst1 harr1
      have hM1 := hM'.setVm2 (by have := hD.vm2; omega) hst1 harr1
      have hI1 := hI'.setVm2 (C.P.e p).toNat (x := s'.mv2) (by omega) (by omega)
      adv
      apply wp_set_eval
      rw [eval_ix hM1.cst hn (by tget; exact hF'.cst) (c := (C.P.e p).toNat) hjn
        (by simp only [Exec.evalExpr]; tget; rw [hj]) rfl]
      adv
      apply wp_if_eval
      simp only [Exec.evalExpr]
      rw [show PTree.get sparse.id.«n» _ = some (.Vint (ir C.P.n)) by tget; exact hF'.n]
      simp (disch := decide) only [temps_gss, temps_gso, RefineCells.I32, typeof, cop]
      have hcr := hI'.cst _ hjn
      rw [ir_eq (hI'.cstI _) ⟨by omega, by omega⟩]
      have hfrc : ∀ le2 : temp_env, (∀ z, z ∉ thIds → PTree.get z le2 = PTree.get z le') →
          Frame thIds le le2 := fun le2 h z hz => (h z hz).trans (hfr z hz)
      by_cases hcn' : s'.cst (C.P.e p).toNat = C.P.n
      · rw [if_neg (by simp [hcn'])]
        apply wp_skip
        rw [if_neg (fun h => h.1 hcn')] at hrun
        exact ⟨by simp, rfl, k, p + 1, hc, ({ s' with vm2 := Sparse.RefineSg.upd s'.vm2 (C.P.e p).toNat s'.mv2 } : St), rfl, by omega, by omega, hrow', hcn, hs1, hs2, hI1, hrun,
          by tget; exact hdi', by tget, by tget; exact hhc', hM1,
          hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))])⟩
      · rw [if_pos (by simp [hcn'])]
        have hc0 : 0 ≤ s'.cst (C.P.e p).toNat := hcr.1
        have hcl : s'.cst (C.P.e p).toNat < C.P.n := by omega
        have hct : (((s'.cst (C.P.e p).toNat).toNat : Nat) : Int) = s'.cst (C.P.e p).toNat :=
          Int.toNat_of_nonneg hc0
        adv
        apply wp_if_eval
        rw [Exec.evalExpr, eval_sx hM1.vm1 (by tget; exact hF'.vm1) (c := (s'.cst (C.P.e p).toNat).toNat)
          (by have := hD.vm1; omega) (by omega) (by tget; rw [hct])]
        rw [show Exec.evalExpr sge empty_env _ m1 (tv sparse.id.«mv1») = some (val.Vint (ir s'.mv1)) by
          simp only [Exec.evalExpr]; tget; exact hmv1']
        simp only [RefineCells.I32, typeof, ne_si, cop]
        have hv1 := hI'.vm1 (s'.cst (C.P.e p).toNat).toNat
        rw [ir_eq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
        by_cases hvm : s'.vm1 (s'.cst (C.P.e p).toNat).toNat = s'.mv1
        · rw [if_neg (by simp [hvm])]
          apply wp_skip
          rw [if_neg (fun h => h.2 hvm)] at hrun
          exact ⟨by simp, rfl, k, p + 1, hc, ({ s' with vm2 := Sparse.RefineSg.upd s'.vm2 (C.P.e p).toNat s'.mv2 } : St), rfl, by omega, by omega, hrow', hcn, hs1, hs2, hI1, hrun,
            by tget; exact hdi', by tget, by tget; exact hhc', hM1,
            hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))])⟩
        · rw [if_pos (by simp [hvm])]
          rw [if_pos ⟨hcn', hvm⟩] at hrun
          by_cases hcN : hc < C.P.n
          · rw [if_pos hcN] at hrun
            adv
            refine wp_sxStore hM1.vm1 (by tget; exact hF'.vm1) (c := (s'.cst (C.P.e p).toNat).toNat)
              (by have := hD.vm1; omega) (by omega) (by tget; rw [hct]) (x := s'.mv1) (by omega)
              (by omega) (by simp only [Exec.evalExpr]; tget; exact hmv1') rfl ?_
            intro m2 hst2 harr2
            have hM2 := hM1.setVm1 (by have := hD.vm1; omega) hst2 harr2
            have hI2 := hI1.setVm1 (s'.cst (C.P.e p).toNat).toNat (x := s'.mv1) (by omega) (by omega)
            adv
            apply wp_set_eval
            simp only [Exec.evalExpr]
            rw [show PTree.get sparse.id.«hitcells» _ = some (.Vint (ir hc)) by tget; exact hhc']
            apply wp_set_eval
            simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
            refine wp_storeI hM2.hcl hn (by tget; exact hF'.hcl) (c := hc) hcN
              (by simp only [Exec.evalExpr]; tget) rfl (x := s'.cst (C.P.e p).toNat)
              (by simp only [Exec.evalExpr]; tget) rfl ?_
            intro m3 hst3 harr3
            have hM3 := hM2.setHcl hcN hst3 harr3
            have hI3 := hI2.setHcl hc (x := s'.cst (C.P.e p).toNat) ⟨by omega, by omega⟩
            exact ⟨rfl, rfl, k, p + 1, hc + 1, ({ s' with vm2 := Sparse.RefineSg.upd s'.vm2 (C.P.e p).toNat s'.mv2, vm1 := Sparse.RefineSg.upd s'.vm1 (s'.cst (C.P.e p).toNat).toNat s'.mv1, hcl := Sparse.RefineSg.upd s'.hcl hc (s'.cst (C.P.e p).toNat) } : St), rfl, by omega, by omega, hrow', by omega, hs1, hs2, hI3,
              hrun, by tget; exact hdi', by tget, by tget; rw [show ((hc + 1 : Nat) : Int) = (hc : Int) + 1 by omega],
              hM3, hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))])⟩
          · rw [if_neg hcN] at hrun
            cases hrun

    · simp only [show ¬ (0 : Int) < k by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      obtain rfl : k = 0 := by omega
      simp only [Sparse.RefineSg.trivHits, Option.some.injEq] at hrun
      subst hrun
      exact hQ _ _ hfr hhc' hM'
  · rintro w t e' le' m' ⟨rfl, rfl, k, p, hc, s', hw, hk31, hpk, hrow, hcn, hs1, hs2, hI', hrun, hdi', hep',
      hhc', hM', hfr⟩
    subst w
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hdi', typeof, cop, ir_sub]
    refine ⟨k, by omega, by simp, rfl, k, p, hc, s', rfl, by omega, hpk, hrow, hcn, hs1, hs2, hI', hrun, ?_,
      by tget; exact hep', by tget; exact hhc', hM', Frame.set' hfr (by simp) _⟩
    rw [temps_gss, show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega]

/-- The trivial hit loop with a non-positive degree exits at once. -/
theorem wp_trivHitsLoop_neg {f : function} {Q : Post} {le : temp_env} {m : mem} {d : Int}
    (hd : d ≤ 0) (hdI : InInt d) (hdi : PTree.get sparse.id.«di» le = some (.Vint (ir d)))
    (hQ : Q.normal E0 empty_env le m) :
    Wp xi sge f trivHitsLoop Q empty_env le m := by
  refine wp_loop (I := fun _ t e' le' m' => t = E0 ∧ e' = empty_env ∧ le' = le ∧ m' = m)
    (J := fun _ _ _ _ _ => False) ?_ ?_ (n := 0) ⟨rfl, rfl, rfl, rfl⟩
  · rintro w t e' le' m' ⟨rfl, rfl, rfl, rfl⟩
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hdi, typeof, cop]
    rw [ir_lt (a := 0) (b := d) ⟨by decide, by decide⟩ hdI]
    simp only [show ¬ (0 : Int) < d by omega, decide_false, Bool.false_eq_true, ite_false]
    apply wp_break
    exact hQ
  · intro _ _ _ _ _ h; exact h.elim

/-- `RESETMARKS(vm2); x = lab[isplit]; ep = e + v[x]; di = d[x];` and the loop. -/
theorem wp_trivHitsS {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    {isplit : Nat} (hi : isplit < C.P.n)
    (hip : PTree.get sparse.id.«isplit» le = some (.Vint (ir isplit)))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir 0)))
    {r : St × Nat} (hr : hitsSt C.P true isplit s = some r)
    (hQ : ∀ le' m', Fix C le' → StT le' r.1 →
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir r.2)) →
      PTree.get sparse.id.«trivsplit» le' = PTree.get sparse.id.«trivsplit» le →
      MemOk C m' r.1 → Q.normal E0 empty_env le' m') :
    Wp xi sge f trivHitsS Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  simp only [hitsSt, ite_true] at hr
  have hI2 := reset2_inv hD hI
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_reset2 hF hM hD hI.mv2 hT.mv2 ?_
  intro le1 m1 hfr1 hmt1 hM1
  have hM2 : MemOk C m1 (reset2St C.P s) := hM1.scal _ _ _ _ _
  have hF1 := hF.frame hfr1
  have hT1 : StT le1 (reset2St C.P s) := ⟨(hfr1 _ (by decide)).trans hT.nactive,
    (hfr1 _ (by decide)).trans hT.numcells, (hfr1 _ (by decide)).trans hT.mv1, hmt1,
    (hfr1 _ (by decide)).trans hT.longcode⟩
  have hlab := hI.lab isplit hi
  have hx : ((s.lab isplit).toNat : Int) = s.lab isplit := Int.toNat_of_nonneg hlab.1
  have hxn : (s.lab isplit).toNat < C.P.n := by omega
  have hdI := hD.d (s.lab isplit).toNat
  have hrows := hD.rows _ hxn
  have g : ∀ le3 : temp_env, Frame thIds (PTree.set sparse.id.«di» (.Vint (ir (C.P.d (s.lab isplit).toNat)))
      (PTree.set sparse.id.«ep» (.Vptr C.be (epOf C.oe (C.P.v (s.lab isplit).toNat)))
      (PTree.set sparse.id.«x» (RefineCells.I32 (reset2St C.P s).lab isplit) le1))) le3 →
      ∀ z, z ∉ thIds → z ≠ sparse.id.«di» → z ≠ sparse.id.«ep» → z ≠ sparse.id.«x» →
      PTree.get z le3 = PTree.get z le1 := fun le3 h z h1 h2 h3 h4 => by
    rw [h z h1]; repeat rw [temps_gso (h := by assumption)]
  have fin : ∀ le3 m3, Frame thIds (PTree.set sparse.id.«di» (.Vint (ir (C.P.d (s.lab isplit).toNat)))
      (PTree.set sparse.id.«ep» (.Vptr C.be (epOf C.oe (C.P.v (s.lab isplit).toNat)))
      (PTree.set sparse.id.«x» (RefineCells.I32 (reset2St C.P s).lab isplit) le1))) le3 →
      PTree.get sparse.id.«hitcells» le3 = some (.Vint (ir r.2)) → MemOk C m3 r.1 →
      Q.normal E0 empty_env le3 m3 := by
    intro le3 m3 hfr3 hhc3 hM3
    obtain ⟨e1, e2, e3, e4, e5⟩ := trivHits_scal C.P _ _ _ _ hr
    refine hQ le3 m3 (hF1.frame (xs := sparse.id.«di» :: sparse.id.«ep» :: sparse.id.«x» :: thIds)
      (fun z hz => g le3 hfr3 z (fun h => hz (by simp [h])) (fun h => hz (by simp [h]))
        (fun h => hz (by simp [h])) (fun h => hz (by simp [h])))) ⟨?_, ?_, ?_, ?_, ?_⟩ hhc3
      (by rw [g le3 hfr3 _ (by decide) (by decide) (by decide) (by decide)]; exact hfr1 _ (by decide)) hM3
    · rw [g le3 hfr3 _ (by decide) (by decide) (by decide) (by decide), e1]; exact hT1.nactive
    · rw [g le3 hfr3 _ (by decide) (by decide) (by decide) (by decide), e2]; exact hT1.numcells
    · rw [g le3 hfr3 _ (by decide) (by decide) (by decide) (by decide), e3]; exact hT1.mv1
    · rw [g le3 hfr3 _ (by decide) (by decide) (by decide) (by decide), e4]; exact hT1.mv2
    · rw [g le3 hfr3 _ (by decide) (by decide) (by decide) (by decide), e5]; exact hT1.longcode
  -- x = lab[isplit]
  adv
  apply wp_set_eval
  rw [eval_ix hM2.lab hn hF1.lab (c := isplit) hi
    (by simp only [Exec.evalExpr]; rw [hfr1 _ (by decide), hip]) rfl]
  adv
  -- ep = e + v[x]
  apply wp_set_eval
  rw [eval_setEp (y := sparse.id.«x») (x := (s.lab isplit).toNat)
    (hF1.frame (xs := [sparse.id.«x»])
      (le' := PTree.set sparse.id.«x» (RefineCells.I32 (reset2St C.P s).lab isplit) le1) (by frm))
    hM2 hD hxn (by tget; simp only [RefineCells.I32, reset2St]; rw [hx])]
  adv
  -- di = d[x]
  apply wp_set_eval
  rw [eval_ixR hM2.d (p := sparse.id.«d») (y := sparse.id.«x») (by tget; exact hF1.d)
    (c := (s.lab isplit).toNat) hxn (by omega)
    (by tget; simp only [RefineCells.I32, reset2St]; rw [hx])]
  have hl2 : (reset2St C.P s).lab = s.lab := rfl
  rw [hl2] at hr
  by_cases hd0 : 0 ≤ C.P.d (s.lab isplit).toNat
  · have hdk : (((C.P.d (s.lab isplit).toNat).toNat : Nat) : Int) = C.P.d (s.lab isplit).toNat :=
      Int.toNat_of_nonneg hd0
    refine wp_trivHitsLoop (s := reset2St C.P s) (k := (C.P.d (s.lab isplit).toNat).toNat)
      (p := C.P.v (s.lab isplit).toNat) (hc := 0)
      (hF1.frame (xs := [sparse.id.«di», sparse.id.«ep», sparse.id.«x»]) ?fr) hD hM2 hI2
      (by have := hdI.2; omega) hrows.1 (fun q hq => hrows.2 q hq) (Nat.zero_le _)
      (by tget; rw [hdk]) (by tget) (by tget; rw [hfr1 _ (by decide)]; exact hhc)
      (by tget; exact hT1.mv1) (by tget; exact hT1.mv2) hr fin
    case fr => frm
  · simp only [show (C.P.d (s.lab isplit).toNat).toNat = 0 by omega, Sparse.RefineSg.trivHits,
      Option.some.injEq] at hr
    subst hr
    refine wp_trivHitsLoop_neg (d := C.P.d (s.lab isplit).toNat) (by omega) hdI (by tget) ?_
    exact fin _ _ (Frame.refl _ _) (by tget; rw [hfr1 _ (by decide)]; exact hhc) hM2

end NautyVerified.Proofs.RefineSg
