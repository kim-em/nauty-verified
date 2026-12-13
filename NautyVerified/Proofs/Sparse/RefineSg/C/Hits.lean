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

/-! ## The hit pass's model facts -/

/-- `Inv`, and `hc ≤ n` hit cells, each below `n`. -/
def HF (P : Par) (st : St × Nat) : Prop :=
  Inv P st.1 ∧ st.2 ≤ P.n ∧ ∀ i < st.2, 0 ≤ st.1.hcl i ∧ st.1.hcl i < P.n

theorem hcl_upd {P : Par} {f : Nat → Int} {hc : Nat} (hcl : ∀ i < hc, 0 ≤ f i ∧ f i < P.n)
    {c : Int} (hc0 : 0 ≤ c) (hc1 : c < P.n) :
    ∀ i < hc + 1, 0 ≤ Sparse.RefineSg.upd f hc c i ∧ Sparse.RefineSg.upd f hc c i < P.n := by
  intro i hi
  simp only [Sparse.RefineSg.upd]
  split
  · exact ⟨hc0, hc1⟩
  · exact hcl i (by omega)

theorem trivHits_facts (P : Par) : ∀ k p (s : St) hc {r : St × Nat}, HF P (s, hc) →
    (∀ q < k, 0 ≤ P.e (p + q) ∧ P.e (p + q) < P.n) →
    Sparse.RefineSg.trivHits P k p (s, hc) = some r → HF P r := by
  intro k
  induction k with
  | zero => intro p s hc r hH _ h; simp only [Sparse.RefineSg.trivHits, Option.some.injEq] at h; subst h; exact hH
  | succ k ih =>
    intro p s hc r ⟨hI, hcn, hcl⟩ hrow h
    dsimp only at hI hcn hcl
    have hrw := hrow 0 (by omega)
    simp only [Nat.add_zero] at hrw
    have hjn : (P.e p).toNat < P.n := by omega
    have hrow' : ∀ q < k, 0 ≤ P.e (p + 1 + q) ∧ P.e (p + 1 + q) < P.n := fun q hq => by
      have := hrow (q + 1) (by omega); rwa [show p + (q + 1) = p + 1 + q by omega] at this
    have hm2 := hI.mv2
    have hm1 := hI.mv1
    have hI1 := hI.setVm2 (P.e p).toNat (x := s.mv2) (by omega) (by omega)
    simp only [Sparse.RefineSg.trivHits] at h
    split at h
    · rename_i hc'
      split at h
      · rename_i hcN
        have hcr := hI.cst _ hjn
        have hne := hc'.1
        exact ih (p + 1) _ (hc + 1)
          ⟨(hI1.setVm1 _ (x := s.mv1) (by omega) (by omega)).setHcl hc (hI.cstI _),
            by omega, hcl_upd hcl hcr.1 (by omega)⟩ hrow' h
      · cases h
    · exact ih (p + 1) _ hc ⟨hI1, hcn, hcl⟩ hrow' h

theorem rowHits_facts (P : Par) : ∀ k p (s : St) hc {r : St × Nat}, HF P (s, hc) →
    (∀ q < k, 0 ≤ P.e (p + q) ∧ P.e (p + q) < P.n) →
    Sparse.RefineSg.rowHits P k p (s, hc) = some r → HF P r := by
  intro k
  induction k with
  | zero => intro p s hc r hH _ h; simp only [Sparse.RefineSg.rowHits, Option.some.injEq] at h; subst h; exact hH
  | succ k ih =>
    intro p s hc r ⟨hI, hcn, hcl⟩ hrow h
    dsimp only at hI hcn hcl
    have hrw := hrow 0 (by omega)
    simp only [Nat.add_zero] at hrw
    have hjn : (P.e p).toNat < P.n := by omega
    have hrow' : ∀ q < k, 0 ≤ P.e (p + 1 + q) ∧ P.e (p + 1 + q) < P.n := fun q hq => by
      have := hrow (q + 1) (by omega); rwa [show p + (q + 1) = p + 1 + q by omega] at this
    have hm1 := hI.mv1
    simp only [Sparse.RefineSg.rowHits] at h
    split at h
    · exact ih (p + 1) _ hc ⟨hI, hcn, hcl⟩ hrow' h
    · rename_i hne
      have hcr := hI.cst _ hjn
      split at h
      · split at h
        · rename_i hvm hcN
          have hI3 := ((hI.setVm1 (s.cst (P.e p).toNat).toNat (x := s.mv1) (by omega) (by omega)).setHcl hc
            (x := s.cst (P.e p).toNat) (hI.cstI _)).zero
            (P.n - (s.cst (P.e p).toNat).toNat) (s.cst (P.e p).toNat).toNat
          exact ih (p + 1) _ (hc + 1) ⟨hI3.setHits _ (i32_inInt _), by omega,
            hcl_upd hcl hcr.1 (by omega)⟩ hrow' h
        · cases h
      · exact ih (p + 1) _ hc ⟨hI.setHits _ (i32_inInt _), hcn, hcl⟩ hrow' h

theorem cellHits_facts (P : Par) (hD : Dims P) : ∀ f i (s : St) hc {r : St × Nat}, i < P.n →
    HF P (s, hc) → Sparse.RefineSg.cellHits P f i (s, hc) = some r → HF P r := by
  intro f
  induction f with
  | zero => intro i s hc r _ hH h; simp only [Sparse.RefineSg.cellHits, Option.some.injEq] at h; subst h; exact hH
  | succ f ih =>
    intro i s hc r hi hH h
    simp only [Sparse.RefineSg.cellHits] at h
    have hI0 : Inv P s := hH.1
    have hx : (s.lab i).toNat < P.n := by have := hI0.lab i hi; omega
    have hrows := hD.rows _ hx
    split at h
    · cases h
    · rename_i st hst
      have hst' := rowHits_facts P _ _ _ _ hH (fun q hq => hrows.2 q hq) hst
      split at h
      · rename_i hgt
        have hi1 : i + 1 < P.n := by
          have := hst'.1.last
          rcases Nat.lt_or_ge (i + 1) P.n with h | h
          · exact h
          · have : i = P.n - 1 := by omega
            subst this; omega
        exact ih (i + 1) st.1 st.2 hi1 hst' h
      · simp only [Option.some.injEq] at h; subst h; exact hst'

/-- After the hit pass: `Inv`, and `hitcells` cells, each a cell start below `n`. -/
theorem hits_facts {P : Par} {s : St} (hD : Dims P) (hI : Inv P s) {triv : Bool} {isplit : Nat}
    (hi : isplit < P.n) {r : St × Nat} (hr : hitsSt P triv isplit s = some r) :
    Inv P r.1 ∧ r.2 ≤ P.n ∧ ∀ i < r.2, 0 ≤ r.1.hcl i ∧ r.1.hcl i < P.n := by
  have h0 : ∀ (t : St), Inv P t → HF P (t, 0) := fun t h => ⟨h, Nat.zero_le _, fun i h => absurd h (by omega)⟩
  cases triv
  · simp only [hitsSt, Bool.false_eq_true, ite_false] at hr
    exact cellHits_facts P hD _ _ _ _ hi (h0 s hI) hr
  · simp only [hitsSt, ite_true] at hr
    have hx : ((reset2St P s).lab isplit).toNat < P.n := by
      have := hI.lab isplit hi; show (s.lab isplit).toNat < P.n; omega
    exact trivHits_facts P _ _ _ _ (h0 _ (reset2_inv hD hI)) (fun q hq => (hD.rows _ hx).2 q hq) hr

end NautyVerified.Proofs.RefineSg
