import NautyVerified.Proofs.Sparse.RefineSg.C.Zero

/-!
# The nontrivial hit pass over one row

`wp_rowHitsLoop`: `for (; di > 0; --di) { j = *ep++; k = cst[j]; if (k != n) {
if (vm1[k] != mv1) { vm1[k] = mv1; hcl[hitcells++] = k; zero the hits of cell k; }
++hits[j]; } }` runs `rowHits`.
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

theorem Inv.zero {P : Par} {s : St} (h : Inv P s) (f k : Nat) :
    Inv P { s with hits := Sparse.RefineSg.zeroCell P s.lab s.ptn f k s.hits } :=
  { h with hits := zeroCell_inI P s.lab s.ptn f k s.hits h.hits }

/-- `hits[j] = hits[j] + 1`, wrapping. -/
theorem wp_hitsInc {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {j : Nat} (hj : j < C.P.n)
    (hjt : PTree.get sparse.id.«j» le = some (.Vint (ir (j : Int))))
    (hQ : ∀ m', MemOk C m' { s with hits := Sparse.RefineSg.upd s.hits j (Sparse.RefineSg.i32 (s.hits j + 1)) } →
      Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix sparse.id.«hits» (tv sparse.id.«j»))
      (.Ebinop .Oadd (ix sparse.id.«hits» (tv sparse.id.«j»)) (ci 1 tint) tint)) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  refine wp_storeI hM.hits hn hF.hits hj (by simp only [Exec.evalExpr, hjt]) rfl
    (x := Sparse.RefineSg.i32 (s.hits j + 1)) ?_ rfl
    (fun m' hst harr => hQ m' (hM.setHits hj hst harr))
  rw [Exec.evalExpr, eval_ix hM.hits hn hF.hits hj (by simp only [Exec.evalExpr, hjt]) rfl]
  simp only [Exec.evalExpr, RefineCells.I32, typeof, cop, ir_add, ir_i32]

abbrev rhIds : List ident :=
  [sparse.id.«di», sparse.id.«j», sparse.id.«ep», sparse.id.«k», idOf 714, idOf 713,
    sparse.id.«hitcells»]

theorem wp_rowHitsLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) (hM : MemOk C m s) (hI : Inv C.P s)
    {k p hc : Nat} (hk31 : k < 2147483648) (hpk : p + k ≤ C.P.elen)
    (hrow : ∀ q < k, 0 ≤ C.P.e (p + q) ∧ C.P.e (p + q) < C.P.n) (hcn : hc ≤ C.P.n)
    (hdi : PTree.get sparse.id.«di» le = some (.Vint (ir k)))
    (hep : PTree.get sparse.id.«ep» le = some (.Vptr C.be (epOf C.oe p)))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc)))
    (hmv1 : PTree.get sparse.id.«mv1» le = some (.Vint (ir s.mv1)))
    {r : St × Nat} (hr : Sparse.RefineSg.rowHits C.P k p (s, hc) = some r)
    (hQ : ∀ le' m', Frame rhIds le le' →
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir r.2)) → MemOk C m' r.1 →
      Inv C.P r.1 → r.1.mv1 = s.mv1 → r.2 ≤ C.P.n →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f rowHitsLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (k p hc : Nat) (s' : St), w = k ∧ k < 2147483648 ∧ p + k ≤ C.P.elen ∧
      (∀ q < k, 0 ≤ C.P.e (p + q) ∧ C.P.e (p + q) < C.P.n) ∧ hc ≤ C.P.n ∧
      s'.mv1 = s.mv1 ∧ Inv C.P s' ∧
      Sparse.RefineSg.rowHits C.P k p (s', hc) = some r ∧
      PTree.get sparse.id.«di» le' = some (.Vint (ir k)) ∧
      PTree.get sparse.id.«ep» le' = some (.Vptr C.be (epOf C.oe p)) ∧
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) ∧
      MemOk C m' s' ∧ Frame rhIds le le'
  let J := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (k p hc : Nat) (s' : St), w = k + 1 ∧ k + 1 < 2147483648 ∧ p + k ≤ C.P.elen ∧
      (∀ q < k, 0 ≤ C.P.e (p + q) ∧ C.P.e (p + q) < C.P.n) ∧ hc ≤ C.P.n ∧
      s'.mv1 = s.mv1 ∧ Inv C.P s' ∧
      Sparse.RefineSg.rowHits C.P k p (s', hc) = some r ∧
      PTree.get sparse.id.«di» le' = some (.Vint (ir ((k + 1 : Nat) : Int))) ∧
      PTree.get sparse.id.«ep» le' = some (.Vptr C.be (epOf C.oe p)) ∧
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) ∧
      MemOk C m' s' ∧ Frame rhIds le le'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := k)
    ⟨rfl, rfl, k, p, hc, s, rfl, hk31, hpk, hrow, hcn, rfl, hI, hr, hdi, hep, hhc, hM, Frame.refl _ _⟩
  · rintro w t e' le' m' ⟨rfl, rfl, k, p, hc, s', hw, hk31, hpk, hrow, hcn, hs1, hI', hrun, hdi', hep',
      hhc', hM', hfr⟩
    subst w
    have hF' := hF.frame hfr
    have hmv1' : PTree.get sparse.id.«mv1» le' = some (.Vint (ir s'.mv1)) := by
      rw [hfr _ (by decide), hmv1, hs1]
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
      simp only [Sparse.RefineSg.rowHits] at hrun
      adv
      apply wp_set_eval
      rw [eval_ep hM' (by omega) hep']
      adv
      apply wp_set_eval
      rw [eval_epInc (by tget; exact hep')]
      adv
      apply wp_set_eval
      rw [eval_ix hM'.cst hn (by tget; exact hF'.cst) (c := (C.P.e p).toNat) hjn
        (by simp only [Exec.evalExpr]; tget; rw [hj]) rfl]
      adv
      apply wp_if_eval
      simp only [Exec.evalExpr]
      rw [show PTree.get sparse.id.«n» _ = some (.Vint (ir C.P.n)) by tget; exact hF'.n]
      simp (disch := decide) only [temps_gss, temps_gso, RefineCells.I32, typeof, cop]
      have hcr := hI'.cst _ hjn
      rw [ir_eq (hI'.cstI _) ⟨by omega, by omega⟩]
      have hfrc : ∀ le2 : temp_env, (∀ z, z ∉ rhIds → PTree.get z le2 = PTree.get z le') →
          Frame rhIds le le2 := fun le2 h z hz => (h z hz).trans (hfr z hz)
      by_cases hcn' : s'.cst (C.P.e p).toNat = C.P.n
      · rw [if_neg (by simp [hcn'])]
        apply wp_skip
        rw [if_pos hcn'] at hrun
        exact ⟨by simp, rfl, k, p + 1, hc, s', rfl, by omega, by omega, hrow', hcn, hs1, hI', hrun,
          by tget; exact hdi', by tget, by tget; exact hhc', hM',
          hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))])⟩
      · rw [if_pos (by simp [hcn'])]
        rw [if_neg hcn'] at hrun
        have hc0 : 0 ≤ s'.cst (C.P.e p).toNat := hcr.1
        have hcl : s'.cst (C.P.e p).toNat < C.P.n := by omega
        have hct : (((s'.cst (C.P.e p).toNat).toNat : Nat) : Int) = s'.cst (C.P.e p).toNat :=
          Int.toNat_of_nonneg hc0
        adv
        apply wp_if_eval
        rw [Exec.evalExpr, eval_sx hM'.vm1 (by tget; exact hF'.vm1) (c := (s'.cst (C.P.e p).toNat).toNat)
          (by have := hD.vm1; omega) (by omega) (by tget; rw [hct])]
        rw [show Exec.evalExpr sge empty_env _ m' (tv sparse.id.«mv1») = some (val.Vint (ir s'.mv1)) by
          simp only [Exec.evalExpr]; tget; exact hmv1']
        simp only [RefineCells.I32, typeof, ne_si, cop]
        have hv1 := hI'.vm1 (s'.cst (C.P.e p).toNat).toNat
        have hmv := hI'.mv1
        rw [ir_eq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
        by_cases hvm : s'.vm1 (s'.cst (C.P.e p).toNat).toNat = s'.mv1
        · rw [if_neg (by simp [hvm])]
          apply wp_skip
          rw [if_neg (fun h => h hvm)] at hrun
          dsimp only
          adv
          refine wp_hitsInc (hF'.frame (xs := rhIds) ?fx) hM' hD hjn ?hj ?_
          case fx => frm
          case hj => tget; rw [hj]
          intro m2 hM2
          exact ⟨by simp, rfl, k, p + 1, hc, ({ s' with hits := Sparse.RefineSg.upd s'.hits (C.P.e p).toNat (Sparse.RefineSg.i32 (s'.hits (C.P.e p).toNat + 1)) } : St), rfl, by omega, by omega, hrow', hcn, hs1,
            hI'.setHits _ (i32_inInt _), hrun,
            by tget; exact hdi', by tget, by tget; exact hhc', hM2,
            hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))])⟩
        · rw [if_pos (by simp [hvm])]
          rw [if_pos hvm] at hrun
          by_cases hcN : hc < C.P.n
          · rw [if_pos hcN] at hrun
            adv
            refine wp_sxStore hM'.vm1 (by tget; exact hF'.vm1) (c := (s'.cst (C.P.e p).toNat).toNat)
              (by have := hD.vm1; omega) (by omega) (by tget; rw [hct]) (x := s'.mv1) (by omega)
              (by omega) (by simp only [Exec.evalExpr]; tget; exact hmv1') rfl ?_
            intro m2 hst2 harr2
            have hM2 := hM'.setVm1 (by have := hD.vm1; omega) hst2 harr2
            have hI2 := hI'.setVm1 (s'.cst (C.P.e p).toNat).toNat (x := s'.mv1) (by omega) (by omega)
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
            refine wp_zeroLoop (hF'.frame (xs := rhIds) ?fz) hM3 hD hI3
              (c := (s'.cst (C.P.e p).toNat).toNat) (by omega) ?hk ?_
            case fz => frm
            case hk => tget; rw [hct]
            intro le4 m4 hfr4 hM4
            have hI4 := hI3.zero (C.P.n - (s'.cst (C.P.e p).toNat).toNat) (s'.cst (C.P.e p).toNat).toNat
            have hfr5 : Frame rhIds le' le4 := fun z hz => by
              rw [hfr4 z (fun h => hz (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl <;> decide))]
              repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
            dsimp only
            adv
            refine wp_hitsInc (hF'.frame hfr5) hM4 hD hjn ?hj2 ?_
            case hj2 => rw [hfr4 _ (by decide)]; tget; rw [hj]
            intro m5 hM5
            exact ⟨by simp, rfl, k, p + 1, hc + 1, ({ ({ s' with vm1 := Sparse.RefineSg.upd s'.vm1 (s'.cst (C.P.e p).toNat).toNat s'.mv1, hcl := Sparse.RefineSg.upd s'.hcl hc (s'.cst (C.P.e p).toNat), hits := Sparse.RefineSg.zeroCell C.P s'.lab s'.ptn (C.P.n - (s'.cst (C.P.e p).toNat).toNat) (s'.cst (C.P.e p).toNat).toNat s'.hits } : St) with hits := Sparse.RefineSg.upd (Sparse.RefineSg.zeroCell C.P s'.lab s'.ptn (C.P.n - (s'.cst (C.P.e p).toNat).toNat) (s'.cst (C.P.e p).toNat).toNat s'.hits) (C.P.e p).toNat (Sparse.RefineSg.i32 (Sparse.RefineSg.zeroCell C.P s'.lab s'.ptn (C.P.n - (s'.cst (C.P.e p).toNat).toNat) (s'.cst (C.P.e p).toNat).toNat s'.hits (C.P.e p).toNat + 1)) } : St),
              rfl, by omega, by omega, hrow', by omega, hs1, hI4.setHits _ (i32_inInt _), hrun,
              by rw [hfr4 _ (by decide)]; tget; exact hdi', by rw [hfr4 _ (by decide)]; tget,
              by rw [hfr4 _ (by decide)]; tget; rw [show ((hc + 1 : Nat) : Int) = (hc : Int) + 1 by omega],
              hM5, fun z hz => (hfr5 z hz).trans (hfr z hz)⟩
          · rw [if_neg hcN] at hrun
            cases hrun
    · simp only [show ¬ (0 : Int) < k by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      obtain rfl : k = 0 := by omega
      simp only [Sparse.RefineSg.rowHits, Option.some.injEq] at hrun
      subst hrun
      exact hQ _ _ hfr hhc' hM' hI' hs1 hcn
  · rintro w t e' le' m' ⟨rfl, rfl, k, p, hc, s', hw, hk31, hpk, hrow, hcn, hs1, hI', hrun, hdi', hep',
      hhc', hM', hfr⟩
    subst w
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hdi', typeof, cop, ir_sub]
    refine ⟨k, by omega, by simp, rfl, k, p, hc, s', rfl, by omega, hpk, hrow, hcn, hs1, hI', hrun, ?_,
      by tget; exact hep', by tget; exact hhc', hM', Frame.set' hfr (by simp) _⟩
    rw [temps_gss, show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega]

end NautyVerified.Proofs.RefineSg
