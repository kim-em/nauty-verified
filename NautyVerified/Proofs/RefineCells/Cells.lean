import NautyVerified.Proofs.RefineCells.Cell

/-!
# The cells loop

`wp_cells`: `for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)` is the model's `cells`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (Par St Scan bit mash)

variable {xi : ExternalCalls}

theorem cells_done {P : Par} : ∀ {k c : Nat} {s s' : St}, P.n ≤ c →
    RefineCells.cells P k c s = some s' → s' = s
  | 0, _, _, _, _, h => by simp [RefineCells.cells] at h; exact h.symm
  | _ + 1, c, _, _, hc, h => by
    simp only [RefineCells.cells, if_neg (show ¬ c < P.n by omega)] at h; exact (Option.some.inj h).symm

/-- The temporaries an iteration sets. -/
abbrev iterIds : List ident := dense.id.«cell1» :: dense.id.«cell2» :: cellIds

theorem wp_cells {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s sF : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hlev : InInt C.P.level) (hrun : RefineCells.cells C.P C.P.n 0 s = some sF)
    (hQ : ∀ le' m', Fix C le' → MemOk C m' sF → StT le' sF → Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«cell1» (ci 0 tint))) cellsLoop) Q empty_env le m := by
  have hn1 := hD.n_le
  have hn2 := hD.m_lt
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c k s₁, v = C.P.n + 1 - c ∧ c ≤ C.P.n ∧ C.P.n - c ≤ k ∧
      RefineCells.cells C.P k c s₁ = some sF ∧ Fix C le' ∧ MemOk C m' s₁ ∧ StT le' s₁ ∧ Inv C.P s₁ ∧
      PTree.get dense.id.«cell1» le' = some (.Vint (ir c))
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c c2 k s₁, v = C.P.n + 1 - c ∧ c ≤ c2 ∧ c2 < C.P.n ∧ C.P.n - (c2 + 1) ≤ k ∧
      RefineCells.cells C.P k (c2 + 1) s₁ = some sF ∧ Fix C le' ∧ MemOk C m' s₁ ∧ StT le' s₁ ∧
      Inv C.P s₁ ∧ PTree.get dense.id.«cell2» le' = some (.Vint (ir c2))
  wpseq
  apply wp_set_eval
  simp only [Exec.evalExpr]
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := C.P.n + 1)
    ⟨rfl, rfl, 0, C.P.n, s, rfl, by omega, by omega, hrun, Fix.frame hF (Frame.set' (Frame.refl iterIds le) (by decide) _),
      hM, ⟨by tget; exact hT.hint, by tget; exact hT.maxpos, by tget; exact hT.longcode⟩, hI, by tget; rfl⟩
  · rintro v t e' le' m' ⟨rfl, rfl, c, k, s₁, rfl, hc, hk, hcl, hF', hM', hT', hI', hc1⟩
    wpseq
    apply wp_if_eval
    simp only [Exec.evalExpr, hc1, hF'.n, typeof, cop]
    rw [ir_lt (a := (c : Int)) (b := (C.P.n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hcn : c < C.P.n
    · simp only [show ((c : Int) < C.P.n) by omega, decide_true, ite_true]
      apply wp_skip
      simp only [E0_append]
      apply wp_seq; simp only [seqPost, Post.after]
      refine wp_cellEnd (C := C) (s := s₁) hF' hM' hD hI'.ptn hI'.last hlev hcn hc1 ?_
      intro le2 hf2 hce1 hce2 hc2
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [RefineCells.cells, if_pos hcn] at hcl
      generalize NautyVerified.RefineCells.cellEnd s₁.ptn C.P.level (C.P.n - c) c = c2 at hce1 hce2 hc2 hcl
      simp only [E0_append]
      have hF2 : Fix C le2 := Fix.frame hF' hf2
      have hc1' : PTree.get dense.id.«cell1» le2 = some (.Vint (ir c)) := (hf2.get (by decide)).trans hc1
      wpseq
      apply wp_if_eval
      simp only [Exec.evalExpr, hc1', hc2, typeof, cop]
      rw [ir_eq (a := (c : Int)) (b := (c2 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases he : c = c2
      · subst he
        simp only [decide_true, ite_true] at hcl ⊢
        apply wp_continue
        exact ⟨rfl, rfl, c, c, k', s₁, rfl, Nat.le_refl _, hcn, by omega, hcl, hF2, hM', ⟨
          (hf2.get (by decide)).trans hT'.hint, (hf2.get (by decide)).trans hT'.maxpos,
          (hf2.get (by decide)).trans hT'.longcode⟩, hI', hc2⟩
      · simp only [show ¬ ((c : Int) = c2) by omega, decide_false, Bool.false_eq_true, ite_false,
          if_neg he] at hcl ⊢
        apply wp_skip
        simp only [E0_append]
        cases hcs : RefineCells.cell C.P c c2 s₁ with
        | none => rw [hcs] at hcl; cases hcl
        | some s₂ =>
          rw [hcs] at hcl
          simp only at hcl
          refine wp_cellBody hF2 hM' hD ⟨(hf2.get (by decide)).trans hT'.hint,
            (hf2.get (by decide)).trans hT'.maxpos, (hf2.get (by decide)).trans hT'.longcode⟩ hI' hlev
            (by omega) hce2 hc1' hc2 hcs ?_
          intro le3 m3 hf3 hM3 hT3 hI3
          have hj : J (C.P.n + 1 - c) E0 empty_env le3 m3 :=
            ⟨rfl, rfl, c, c2, k', s₂, rfl, hce1, hce2, by omega, hcl, Fix.frame hF2 hf3, hM3, hT3, hI3,
              (hf3.get (by decide)).trans hc2⟩
          exact ⟨hj, hj⟩
    · simp only [show ¬ ((c : Int) < C.P.n) by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      obtain rfl := cells_done (by omega) hcl
      exact hQ le' m' hF' hM' hT'
  · rintro v t e' le' m' ⟨rfl, rfl, c, c2, k, s₁, rfl, hcc, hc2n, hk, hcl, hF', hM', hT', hI', hc2⟩
    wpseq
    apply wp_set_eval
    simp only [Exec.evalExpr, hc2, typeof, cop, ir_add]
    refine ⟨C.P.n + 1 - (c2 + 1), by omega, rfl, rfl, c2 + 1, k, s₁, rfl, by omega, hk, hcl,
      Fix.frame hF' (Frame.set' (Frame.refl iterIds le') (by decide) _), hM',
      ⟨by tget; exact hT'.hint, by tget; exact hT'.maxpos, by tget; exact hT'.longcode⟩, hI', ?_⟩
    tget; push_cast; rfl

end NautyVerified.Proofs.RefineCells
