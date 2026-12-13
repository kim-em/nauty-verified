import NautyVerified.Proofs.Sparse.RefineSg.C.Step
import NautyVerified.Proofs.Sparse.RefineSg.C.Init

/-!
# `CELLSTART` and the main loop

`wp_init`: `if (a->init) { CELLSTART }` runs `initSt`. `wp_main`: the main loop runs
`mainLoop` to its end (one `step` per iteration, `wp_step` in `C/Step.lean`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs)

variable {xi : ExternalCalls}

/-- The temporaries `CELLSTART` sets. -/
abbrev initIds : List ident := [sparse.id.«i», sparse.id.«j», idOf 703]

theorem wp_init {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P (initSt C.P s))
    (hinit : ∃ i : Lib.Integers.int, Exec.evalExpr sge empty_env le m (fld sparse.id.«init» tint) =
      some (.Vint i) ∧ (C.P.init = !(Lib.Integers.Int.eq i Lib.Integers.Int.zero)))
    (hQ : ∀ le' m', Frame initIds le le' → MemOk C m' (initSt C.P s) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f (sk (.Sifthenelse (fld sparse.id.«init» tint)
      (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) startsLoop) .Sskip)) Q empty_env le m := by
  obtain ⟨i, hev, hb⟩ := hinit
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_if_eval
  rw [hev]
  simp only [typeof, show Cfrontend.Cop.bool_val (.Vint i) tint m = some (!(Lib.Integers.Int.eq i Lib.Integers.Int.zero)) from rfl, ← hb]
  cases hP : C.P.init
  · simp only [Bool.false_eq_true, ite_false]
    apply wp_skip
    have : initSt C.P s = s := by simp [initSt, hP]
    exact hQ le m (Frame.refl _ _) (by rw [this]; exact hM)
  · simp only [ite_true]
    have hI' := hI
    simp only [initSt, hP, ite_true] at hI'
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, E0_append]
    have hfr0 : Frame initIds le (PTree.set sparse.id.«i» (.Vint (ir ((0 : Nat) : Int))) le) :=
      Frame.set' (Frame.refl _ _) (by simp) _
    refine wp_starts (c0 := s.cst) (Fix.frame hF hfr0) hM hD ⟨hI'.last, hI'.lab, hI'.ptn⟩
      (Nat.zero_le _) (Nat.le_refl _) (temps_gss _ _ _) ?_
    intro le' m' hfr hM'
    have : initSt C.P s = { s with cst := Sparse.RefineSg.starts C.P s.lab s.ptn C.P.n 0 s.cst } := by
      simp [initSt, hP]
    rw [this] at hQ
    exact hQ le' m' (fun z hz => (hfr z hz).trans (hfr0 z hz)) hM'

theorem cast_bool (b : Bool) (m : mem) :
    Cfrontend.Cop.sem_cast (Val.of_bool b) tint tbool m = some (Val.of_bool b) := by
  cases b <;> rfl

theorem bool_val_of_bool (b : Bool) (m : mem) :
    Cfrontend.Cop.bool_val (Val.of_bool b) tint m = some b := by
  cases b <;> rfl

theorem bool_val_zero (m : mem) :
    Cfrontend.Cop.bool_val (.Vint (Lib.Integers.Int.repr (zOfInt 0))) tint m = some false := rfl

theorem wp_main {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s s2 : St} {k : Nat}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hrun : Sparse.RefineSg.mainLoop C.P k s = some s2)
    (hQ : ∀ le' m', Fix C le' → MemOk C m' s2 → StT le' s2 → Inv C.P s2 → Q.normal E0 empty_env le' m') :
    Wp xi sge f mainLoop Q empty_env le m := by
  have hn31 : C.P.n < 2147483648 := by have := hD.m_lt; have := hD.n_le; omega
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ s₁, Sparse.RefineSg.mainLoop C.P v s₁ = some s2 ∧ Fix C le' ∧ MemOk C m' s₁ ∧
      StT le' s₁ ∧ Inv C.P s₁
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k s₁, k < v ∧ Sparse.RefineSg.mainLoop C.P k s₁ = some s2 ∧ Fix C le' ∧
      MemOk C m' s₁ ∧ StT le' s₁ ∧ Inv C.P s₁
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := k) ⟨rfl, rfl, s, hrun, hF, hM, hT, hI⟩
  · rintro v t e' le' m' ⟨rfl, rfl, s₁, hrun₁, hF', hM', hT', hI'⟩
    have hna := hI'.nact
    have hnc := hI'.nc
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip; simp only [E0_append]
    apply wp_if_eval
    simp only [Exec.evalExpr, hT'.nactive, typeof, cop]
    rw [ir_lt (a := 0) (b := (s₁.nactive : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hF1 : ∀ x : val, Fix C (PTree.set (idOf 704) x le') := fun x =>
      Fix.frame hF' (Frame.set' (x := idOf 704) (Frame.refl [idOf 704] le') (by decide) x)
    have hT1 : ∀ x : val, StT (PTree.set (idOf 704) x le') s₁ := fun x =>
      StT.frame hT' (Frame.set' (x := idOf 704) (Frame.refl [idOf 704] le') (by decide) x)
    by_cases hg : 0 < s₁.nactive ∧ s₁.numcells < C.P.n
    · obtain ⟨k', rfl⟩ : ∃ k', v = k' + 1 := by
        rcases v with _ | k'
        · simp [Sparse.RefineSg.mainLoop, hg] at hrun₁
        · exact ⟨k', rfl⟩
      simp only [Sparse.RefineSg.mainLoop, hg, and_self, ite_true] at hrun₁
      obtain ⟨s₂, hs₂, hrun₂⟩ : ∃ s₂, Sparse.RefineSg.step C.P s₁ = some s₂ ∧
          Sparse.RefineSg.mainLoop C.P k' s₂ = some s2 := by
        revert hrun₁; cases Sparse.RefineSg.step C.P s₁ <;> simp
      simp only [show (0 : Int) < s₁.nactive by omega, decide_true, ite_true]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip; simp only [E0_append]
      apply wp_set_eval
      simp only [Exec.evalExpr, hT'.numcells, hF'.n, typeof, cop]
      rw [ir_lt (a := s₁.numcells) (b := (C.P.n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      simp only [cast_bool, decide_eq_true (show s₁.numcells < (C.P.n : Int) by omega), E0_append]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, ite_true]
      apply wp_skip
      refine wp_step (hF1 _) hM' hD (hT1 _) hI' hg hs₂ ?_
      intro le2 m2 hF2 hM2 hT2
      exact ⟨rfl, rfl, k', _, Nat.lt_succ_self k', hrun₂, hF2, hM2, hT2, inv_step hD hI' hg hs₂⟩
    · have e2 : s₁ = s2 := by
        rcases v with _ | k' <;> simpa [Sparse.RefineSg.mainLoop, hg] using hrun₁
      subst e2
      by_cases hna0 : 0 < s₁.nactive
      · simp only [show (0 : Int) < s₁.nactive by omega, decide_true, ite_true]
        apply wp_seq; simp only [seqPost, Post.after]
        apply wp_skip; simp only [E0_append]
        apply wp_set_eval
        simp only [Exec.evalExpr, hT'.numcells, hF'.n, typeof, cop]
        rw [ir_lt (a := s₁.numcells) (b := (C.P.n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
        simp only [cast_bool, decide_eq_false (show ¬ s₁.numcells < (C.P.n : Int) by omega), E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, Bool.false_eq_true, ite_false]
        apply wp_break
        simpa using hQ _ m' (hF1 _) hM' (hT1 _) hI'
      · simp only [show ¬ (0 : Int) < s₁.nactive by omega, decide_false, Bool.false_eq_true, ite_false]
        apply wp_set_eval
        simp only [Exec.evalExpr, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
        apply wp_break
        simpa using hQ _ m' (hF1 _) hM' (hT1 _) hI'
  · rintro v t e' le' m' ⟨rfl, rfl, k', s₁, hk, hrun₁, hF', hM', hT', hI'⟩
    apply wp_skip
    exact ⟨k', hk, rfl, rfl, s₁, hrun₁, hF', hM', hT', hI'⟩

theorem StT.init {le : temp_env} {P : Par} {s : St} (h : StT le s) : StT le (initSt P s) := by
  unfold initSt; split
  · exact ⟨h.1, h.2, h.3, h.4, h.5⟩
  · exact h

end NautyVerified.Proofs.RefineSg
