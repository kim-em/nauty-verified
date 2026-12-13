import NautyVerified.Proofs.Sparse.RefineSg.C.Rows

/-!
# The nontrivial hit pass

`wp_cellHitsLoop`: `do { x = lab[isplit]; ep = e + v[x]; di = d[x]; row of x }
while (ptn[isplit++] > level);` runs `cellHits`.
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

/-- The scalars a hit pass keeps. -/
def Scal (s t : St) : Prop :=
  t.nactive = s.nactive ∧ t.numcells = s.numcells ∧ t.mv1 = s.mv1 ∧ t.mv2 = s.mv2 ∧
    t.longcode = s.longcode

theorem Scal.refl (s : St) : Scal s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Scal.trans {s t u : St} (h : Scal s t) (h' : Scal t u) : Scal s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

theorem rowHits_scal (P : Par) : ∀ k p (s : St) hc {r : St × Nat},
    Sparse.RefineSg.rowHits P k p (s, hc) = some r → Scal s r.1 := by
  intro k
  induction k with
  | zero =>
    intro p s hc r h; simp only [Sparse.RefineSg.rowHits, Option.some.injEq] at h; subst h
    exact Scal.refl _
  | succ k ih =>
    intro p s hc r h
    simp only [Sparse.RefineSg.rowHits] at h
    split at h
    · exact ih (p + 1) _ hc h
    · split at h
      · split at h
        · have := ih (p + 1) _ (hc + 1) h; exact this
        · cases h
      · have := ih (p + 1) _ hc h; exact this

theorem cellHits_scal (P : Par) : ∀ f i (s : St) hc {r : St × Nat},
    Sparse.RefineSg.cellHits P f i (s, hc) = some r → Scal s r.1 := by
  intro f
  induction f with
  | zero =>
    intro i s hc r h; simp only [Sparse.RefineSg.cellHits, Option.some.injEq] at h; subst h
    exact Scal.refl _
  | succ f ih =>
    intro i s hc r h
    simp only [Sparse.RefineSg.cellHits] at h
    split at h
    · cases h
    · rename_i st hst
      have h1 := rowHits_scal P _ _ _ _ hst
      split at h
      · exact h1.trans (ih (i + 1) st.1 st.2 h)
      · simp only [Option.some.injEq] at h; subst h; exact h1

/-- A row with a non-positive degree is skipped at once. -/
theorem wp_rowHitsLoop_neg {f : function} {Q : Post} {le : temp_env} {m : mem} {d : Int}
    (hd : d ≤ 0) (hdI : InInt d) (hdi : PTree.get sparse.id.«di» le = some (.Vint (ir d)))
    (hQ : Q.normal E0 empty_env le m) :
    Wp xi sge f rowHitsLoop Q empty_env le m := by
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

abbrev chIds : List ident :=
  [sparse.id.«x», sparse.id.«isplit», idOf 712, sparse.id.«di», sparse.id.«j», sparse.id.«ep»,
    sparse.id.«k», idOf 714, idOf 713, sparse.id.«hitcells»]

theorem wp_cellHitsLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) (hM : MemOk C m s) (hI : Inv C.P s)
    {i0 : Nat} (hi0 : i0 < C.P.n)
    (hip : PTree.get sparse.id.«isplit» le = some (.Vint (ir i0)))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir 0)))
    (hmv1 : PTree.get sparse.id.«mv1» le = some (.Vint (ir s.mv1)))
    {r : St × Nat} (hr : Sparse.RefineSg.cellHits C.P (C.P.n - i0) i0 (s, 0) = some r)
    (hQ : ∀ le' m', Frame chIds le le' →
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir r.2)) → MemOk C m' r.1 →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f cellHitsLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (i g hc : Nat) (s' : St), i < C.P.n ∧ C.P.n - i ≤ g ∧ v = C.P.n - i ∧
      Sparse.RefineSg.cellHits C.P g i (s', hc) = some r ∧ hc ≤ C.P.n ∧ s'.mv1 = s.mv1 ∧
      Inv C.P s' ∧
      PTree.get sparse.id.«isplit» le' = some (.Vint (ir i)) ∧
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) ∧
      MemOk C m' s' ∧ Frame chIds le le'
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (i g : Nat) (st : St × Nat), i < C.P.n ∧ C.P.n - i ≤ g + 1 ∧ v = C.P.n - i ∧
      (if st.1.ptn i > C.P.level then Sparse.RefineSg.cellHits C.P g (i + 1) st else some st) = some r ∧
      st.2 ≤ C.P.n ∧ st.1.mv1 = s.mv1 ∧ Inv C.P st.1 ∧
      PTree.get sparse.id.«isplit» le' = some (.Vint (ir i)) ∧
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir st.2)) ∧
      MemOk C m' st.1 ∧ Frame chIds le le'
  refine wp_loop (I := I) (J := J) ?_ ?_
    (n := C.P.n - i0) ⟨rfl, rfl, i0, C.P.n - i0, 0, s, hi0, Nat.le_refl _, rfl, hr, Nat.zero_le _,
      rfl, hI, hip, hhc, hM, Frame.refl _ _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, i, g, hc, s', hi2, hg, rfl, hrun, hcn, hs1, hI', hip', hhc',
      hM', hfr⟩
    have hF' := hF.frame hfr
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [Sparse.RefineSg.cellHits] at hrun
    have hlab := hI'.lab i hi2
    have hx : ((s'.lab i).toNat : Int) = s'.lab i := Int.toNat_of_nonneg hlab.1
    have hxn : (s'.lab i).toNat < C.P.n := by omega
    have hdI := hD.d (s'.lab i).toNat
    have hrows := hD.rows _ hxn
    have hmv1' : PTree.get sparse.id.«mv1» le' = some (.Vint (ir s'.mv1)) := by
      rw [hfr _ (by decide), hmv1, hs1]
    adv
    apply wp_set_eval
    rw [eval_ix hM'.lab hn hF'.lab (c := i) hi2 (by simp only [Exec.evalExpr]; exact hip') rfl]
    adv
    apply wp_set_eval
    rw [eval_setEp (y := sparse.id.«x») (x := (s'.lab i).toNat)
      (hF'.frame (xs := [sparse.id.«x»])
        (le' := PTree.set sparse.id.«x» (RefineCells.I32 s'.lab i) le') (by frm))
      hM' hD hxn (by tget; simp only [RefineCells.I32]; rw [hx])]
    adv
    apply wp_set_eval
    rw [eval_ixR hM'.d (p := sparse.id.«d») (y := sparse.id.«x») (by tget; exact hF'.d)
      (c := (s'.lab i).toNat) hxn (by omega)
      (by tget; simp only [RefineCells.I32]; rw [hx])]
    have fin : ∀ le3 m3 (st : St × Nat), Frame rhIds (PTree.set sparse.id.«di» (.Vint (ir (C.P.d (s'.lab i).toNat)))
        (PTree.set sparse.id.«ep» (.Vptr C.be (epOf C.oe (C.P.v (s'.lab i).toNat)))
        (PTree.set sparse.id.«x» (RefineCells.I32 s'.lab i) le'))) le3 →
        Sparse.RefineSg.rowHits C.P (C.P.d (s'.lab i).toNat).toNat (C.P.v (s'.lab i).toNat) (s', hc) = some st →
        PTree.get sparse.id.«hitcells» le3 = some (.Vint (ir st.2)) → MemOk C m3 st.1 →
        Inv C.P st.1 → st.1.mv1 = s.mv1 → st.2 ≤ C.P.n →
        J (C.P.n - i) E0 empty_env le3 m3 := by
      intro le3 m3 st hfr3 hst hhc3 hM3 hI3 hm3 hc3
      rw [hst] at hrun
      have hfr4 : Frame chIds le' le3 := fun z hz => by
        rw [hfr3 z (fun h => hz (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
        repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
      exact ⟨rfl, rfl, i, g, st, hi2, hg, rfl, hrun, hc3, hm3, hI3,
        by rw [hfr3 _ (by decide)]; tget; exact hip', hhc3, hM3, fun z hz => (hfr4 z hz).trans (hfr z hz)⟩
    by_cases hd0 : 0 ≤ C.P.d (s'.lab i).toNat
    · have hdk : (((C.P.d (s'.lab i).toNat).toNat : Nat) : Int) = C.P.d (s'.lab i).toNat :=
        Int.toNat_of_nonneg hd0
      cases hrh : Sparse.RefineSg.rowHits C.P (C.P.d (s'.lab i).toNat).toNat (C.P.v (s'.lab i).toNat) (s', hc) with
      | none => rw [hrh] at hrun; cases hrun
      | some st =>
        refine wp_rowHitsLoop (s := s') (k := (C.P.d (s'.lab i).toNat).toNat)
          (p := C.P.v (s'.lab i).toNat) (hc := hc)
          (hF'.frame (xs := [sparse.id.«di», sparse.id.«ep», sparse.id.«x»]) ?fr) hD hM' hI'
          (by have := hdI.2; omega) hrows.1 (fun q hq => hrows.2 q hq) hcn
          (by tget; rw [hdk]) (by tget) (by tget; exact hhc') (by tget; exact hmv1') hrh ?_
        case fr => frm
        intro le3 m3 hfr3 hhc3 hM3 hI3 hm3 hc3
        exact fin le3 m3 st hfr3 hrh hhc3 hM3 hI3 (hm3.trans hs1) hc3
    · have hrh : Sparse.RefineSg.rowHits C.P (C.P.d (s'.lab i).toNat).toNat (C.P.v (s'.lab i).toNat) (s', hc) = some (s', hc) := by
        simp only [show (C.P.d (s'.lab i).toNat).toNat = 0 by omega, Sparse.RefineSg.rowHits]
      refine wp_rowHitsLoop_neg (d := C.P.d (s'.lab i).toNat) (by omega) hdI (by tget) ?_
      exact fin _ _ (s', hc) (Frame.refl _ _) hrh (by tget; exact hhc') hM' hI' hs1 hcn
  · rintro v t e' le' m' ⟨rfl, rfl, i, g, st, hi2, hg, rfl, hrun, hcn, hs1, hI', hip', hhc', hM2, hfr⟩
    have hF' := hF.frame hfr
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hip', E0_append]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add, E0_append]
    apply wp_if_eval
    have hpe := eval_ix (ge := sge) (e := empty_env)
      (le := PTree.set sparse.id.«isplit» (.Vint (ir ((i : Int) + 1))) (PTree.set (idOf 712) (.Vint (ir i)) le'))
      hM2.ptn hn (by rw [temps_gso (i := sparse.id.«ptn») (j := sparse.id.«isplit»),
        temps_gso (i := sparse.id.«ptn») (j := idOf 712)]; exact hF'.ptn)
      (a := tv (idOf 712)) (c := i) hi2
      (by simp only [Exec.evalExpr]; rw [temps_gso, temps_gss]) rfl
    rw [Exec.evalExpr, hpe]
    simp only [Exec.evalExpr]
    rw [temps_gso (i := sparse.id.«level») (j := sparse.id.«isplit»),
      temps_gso (i := sparse.id.«level») (j := idOf 712), hF'.level]
    simp only [RefineCells.I32, typeof, cop]
    rw [ir_lt hD.lev (hI'.ptn i)]
    have hfr2 : Frame chIds le
        (PTree.set sparse.id.«isplit» (.Vint (ir ((i : Int) + 1))) (PTree.set (idOf 712) (.Vint (ir i)) le')) :=
      Frame.set' (Frame.set' hfr (by simp) _) (by simp) _
    by_cases hgt : C.P.level < st.1.ptn i
    · rw [ite_eq_left (by simpa using hgt)]
      simp only [gt_iff_lt, hgt, ite_true] at hrun
      have hi3 : i + 1 < C.P.n := by
        have := hI'.last
        rcases Nat.lt_or_ge (i + 1) C.P.n with h | h
        · exact h
        · have : i = C.P.n - 1 := by omega
          subst this; omega
      apply wp_skip
      refine ⟨C.P.n - (i + 1), by omega, by simp, rfl, i + 1, g, st.2, st.1, hi3, by omega, rfl, hrun,
        hcn, hs1, hI', ?_, by tget; exact hhc', hM2, hfr2⟩
      rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]
    · rw [ite_eq_right (by simpa using hgt)]
      simp only [gt_iff_lt, hgt, ite_false, Option.some.injEq] at hrun
      apply wp_break
      subst hrun
      exact hQ _ _ hfr2 (by tget; exact hhc') hM2

end NautyVerified.Proofs.RefineSg
