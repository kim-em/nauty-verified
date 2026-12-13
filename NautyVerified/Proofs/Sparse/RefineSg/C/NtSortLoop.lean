import NautyVerified.Proofs.Sparse.RefineSg.C.NtStep

/-!
# `sortindirect`'s stack loop

`wp_sortLoop`: `sortLoop` (pop, then insertion sort or one partition step) against the
model's `sortLoop`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base fofs_unsigned I32)

variable {xi : ExternalCalls}

theorem pushIf_top {st : Option ((Nat → Int) × Nat)} {off len : Int} {stk : Nat → Int} {t : Nat}
    (hst : ∀ a b, st = some (a, b) → b ≤ 40) (h : Sparse.RefineSg.pushIf st off len = some (stk, t)) :
    t ≤ 40 := by
  rcases st with _ | ⟨a, b⟩
  · simp [Sparse.RefineSg.pushIf] at h
  · have := hst _ _ rfl
    simp only [Sparse.RefineSg.pushIf, Sparse.RefineSg.push] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega

theorem partStep_top {y : Nat → Int} {x0 nn : Nat} {lab stk : Nat → Int} {top : Nat} (ht : top ≤ 40)
    {r : (Nat → Int) × (Nat → Int) × Nat} (he : Sparse.RefineSg.partStep y x0 nn lab stk top = some r) :
    r.2.2 ≤ 40 := by
  unfold Sparse.RefineSg.partStep at he
  dsimp only at he
  have h0 : ∀ a b, some (stk, top) = some (a, b) → b ≤ 40 := by
    intro a b e; simp only [Option.some.injEq, Prod.mk.injEq] at e; omega
  have key : ∀ (L : Nat → Int) (q : Option ((Nat → Int) × Nat)), (∀ a b, q = some (a, b) → b ≤ 40) →
      q.map (fun x => (L, x.1, x.2)) = some r → r.2.2 ≤ 40 := by
    intro L q hq e
    rcases q with _ | ⟨stk1, top1⟩
    · cases e
    · simp only [Option.map_some, Option.some.injEq] at e
      subst e
      exact hq _ _ rfl
  refine key _ _ ?_ he
  intro a b h
  split at h <;> exact pushIf_top (fun a b h => pushIf_top h0 h) h

/-- The temporaries `sortLoop` writes. -/
abbrev soIds : List ident := [sparse.id.«x0», sparse.id.«nn»] ++ isIds ++ psIds

/-- `while (top > 0) { --top; pop; insertion sort or partition step }` against `sortLoop`. -/
theorem wp_sortLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) (hI : Inv C.P s) {L stk : Nat → Int} {t g : Nat}
    (hM : MemOk C m { s with lab := L, stk := stk }) (hL : LabOK C.P.n L) (hS : StkOK C.P.n stk t)
    (ht40 : t ≤ 40) (htop : PTree.get sparse.id.«top» le = some (.Vint (ir (t : Int))))
    {R : (Nat → Int) × (Nat → Int)} (hr : Sparse.RefineSg.sortLoop s.hits g (L, stk, t) = some R)
    (hQ : ∀ le' m', Frame soIds le le' → MemOk C m' { s with lab := R.1, stk := R.2 } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f sortLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have ii : ∀ a : Int, -2147483648 ≤ a → a < 2147483648 → InInt a := fun _ h1 h2 => ⟨h1, h2⟩
  refine wp_loopE
    (I := fun w le' m' => ∃ (L' stk' : Nat → Int) (t' : Nat), LabOK C.P.n L' ∧ StkOK C.P.n stk' t' ∧ t' ≤ 40 ∧
      Sparse.RefineSg.sortLoop s.hits w (L', stk', t') = some R ∧
      PTree.get sparse.id.«top» le' = some (.Vint (ir (t' : Int))) ∧
      MemOk C m' { s with lab := L', stk := stk' } ∧ Frame soIds le le')
    (J := fun w le' m' => ∃ w' < w, ∃ (L' stk' : Nat → Int) (t' : Nat), LabOK C.P.n L' ∧ StkOK C.P.n stk' t' ∧
      t' ≤ 40 ∧ Sparse.RefineSg.sortLoop s.hits w' (L', stk', t') = some R ∧
      PTree.get sparse.id.«top» le' = some (.Vint (ir (t' : Int))) ∧
      MemOk C m' { s with lab := L', stk := stk' } ∧ Frame soIds le le')
    ?_ ?_ (n := g) ⟨L, stk, t, hL, hS, ht40, hr, htop, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨L', stk', t', hL', hS', ht', hrun, htop', hM', hfr⟩
    have hF' := hF.frame hfr
    have hI' : Inv C.P { s with lab := L', stk := stk' } := (hI.wLab hL').wStk hS'.2
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, htop', typeof, cop]
    rw [ir_lt (a := 0) (b := (t' : Int)) (by decide) (ii _ (by omega) (by omega))]
    by_cases h0 : t' = 0
    · subst h0
      simp only [show ¬ (0 : Int) < ((0 : Nat) : Int) by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      have e : (L', stk') = R := by
        cases w <;> simpa only [Sparse.RefineSg.sortLoop, Option.some.injEq] using hrun
      subst e
      exact ⟨by tr, by tr, hQ _ _ hfr hM'⟩
    obtain ⟨t1, rfl⟩ : ∃ t1, t' = t1 + 1 := ⟨t' - 1, by omega⟩
    obtain ⟨w1, rfl⟩ : ∃ w1, w = w1 + 1 := by
      cases w with
      | zero => simp [Sparse.RefineSg.sortLoop] at hrun
      | succ w1 => exact ⟨w1, rfl⟩
    simp only [show (0 : Int) < ((t1 + 1 : Nat) : Int) by omega, decide_true, ite_true]
    simp only [Sparse.RefineSg.sortLoop] at hrun
    have hst := hS'.1 t1 (by omega)
    have hS1 : StkOK C.P.n stk' t1 := ⟨fun t2 h2 => hS'.1 t2 (by omega), hS'.2⟩
    generalize hx : (stk' (2 * t1)).toNat = x0 at hrun
    generalize hnn : (stk' (2 * t1 + 1)).toNat = nn at hrun
    have hs : x0 + nn ≤ C.P.n := by omega
    apply wp_skip
    adv
    refine wp_setE (v := .Vint (ir (t1 : Int))) (by evq [htop']) ?_
    adv
    refine wp_setE (v := .Vint (ir (x0 : Int)))
      (by rw [eval_stkI (s := { s with lab := L', stk := stk' }) hF'.st hM' (c := 2 * t1) (by omega)
            (eval_2t (by tget)) rfl]; exact ir_congr (by dsimp only; omega)) ?_
    adv
    refine wp_setE (v := .Vint (ir (nn : Int)))
      (by rw [eval_stkI (s := { s with lab := L', stk := stk' }) hF'.st.st hM' (c := 2 * t1 + 1) (by omega)
            (eval_2t1 (by tget)) rfl]; exact ir_congr (by dsimp only; omega)) ?_
    have hfr3 : Frame soIds le (PTree.set sparse.id.«nn» (.Vint (ir (nn : Int)))
        (PTree.set sparse.id.«x0» (.Vint (ir (x0 : Int)))
          (PTree.set sparse.id.«top» (.Vint (ir (t1 : Int))) le'))) :=
      Frame.set' (Frame.set' (Frame.set' hfr (by decide) _) (by decide) _) (by decide) _
    have hF3 := hF.frame hfr3
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop]
    rw [ir_lt (a := (nn : Int)) (b := 11) (ii _ (by omega) (by omega)) (by decide)]
    by_cases h11 : nn < 11
    · simp only [show (nn : Int) < 11 by omega, decide_true, ite_true]
      rw [if_pos h11] at hrun
      adv
      refine wp_setE (v := .Vint (ir ((1 : Nat) : Int))) rfl ?_
      refine wp_insSort (s := { s with lab := L', stk := stk' }) (x0 := x0) (nn := nn) (i0 := 1) (g0 := nn)
        hF3.st hM' hD hI' hL' hs (Nat.le_refl _) (by decide) (by omega) (by tget) (by tget) (by tget) ?_
      intro le4 m4 hfr4 hM4
      apply wp_continue
      have hf4 : Frame soIds le le4 := by
        intro z hz
        rw [hfr4 z (nmem_sub (by decide) hz)]
        rw [temps_gso (h := fun e => hz (by subst e; simp))]
        exact hfr3 z hz
      refine ⟨by tr, by tr, w1, by omega, _, stk', t1, insSort_ok hn s.hits hs _ _ _ hL', hS1, by omega, hrun,
        (hfr4 _ (by decide)).trans (by tget), hM4, hf4⟩
    · simp only [show ¬ (nn : Int) < 11 by omega, decide_false, Bool.false_eq_true, ite_false]
      rw [if_neg h11] at hrun
      split at hrun
      · cases hrun
      rename_i st hps
      obtain ⟨L2, stk2, t2⟩ := st
      obtain ⟨g1, g2⟩ := partStep_ok hn s.hits hs (by omega) hL' hS1 hps
      have g3 := partStep_top (by omega) hps
      apply wp_skip
      refine wp_partStep (s := { s with lab := L', stk := stk' }) hF3 hM' hD hI' hs (by omega)
        (by tget) (by tget) (by tget) hps ?_
      intro le4 m4 hfr4 ht4 hM4
      have hf4 : Frame soIds le le4 := fun z hz => (hfr4 z (nmem_sub (by decide) hz)).trans (hfr3 z hz)
      exact ⟨by tr, by tr, w1, by omega, L2, stk2, t2, g1, g2, g3, hrun, ht4, hM4, hf4⟩
  · rintro w le' m' ⟨w', hw', L', stk', t', h1, h2, h3, h4, h5, h6, h7⟩
    apply wp_skip
    exact ⟨by tr, by tr, w', hw', L', stk', t', h1, h2, h3, h4, h5, h6, h7⟩

end NautyVerified.Proofs.RefineSg
