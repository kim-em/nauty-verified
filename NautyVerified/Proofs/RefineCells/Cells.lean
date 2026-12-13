import NautyVerified.Proofs.RefineCells.Cell

/-!
# The cells loop

`wp_cells`: `for (cell1 = 0; cell1 < n; cell1 = next)`, the walk over clist's cell list, is
the model's `cells`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (Par St Scan bit mash)

variable {xi : ExternalCalls}

theorem cells_done {P : Par} : ∀ {k c p : Nat} {s s' : St}, P.n ≤ c →
    RefineCells.cells P k c p s = some s' → s' = s
  | 0, c, _, _, _, hc, h => by
    simp only [RefineCells.cells, if_neg (show ¬ c < P.n by omega)] at h; exact (Option.some.inj h).symm
  | _ + 1, c, _, _, _, hc, h => by
    simp only [RefineCells.cells, if_neg (show ¬ c < P.n by omega)] at h; exact (Option.some.inj h).symm

/-- The walk on a nonsingleton cell, whose end `posp[c]` the model accepts, is `cell`
followed by `after`. -/
theorem cells_cell {P : Par} {k c p : Nat} {s s' : St} (hc : c < P.n) (hnx : ¬ s.count c ≤ c)
    (hg : (c : Int) ≤ s.posp c ∧ s.posp c < P.n) (hne : ¬ c = (s.posp c).toNat)
    (hcs : RefineCells.cell P c (s.posp c).toNat s = some s') :
    RefineCells.cells P (k + 1) c p s =
      match after P s s' c (s.posp c).toNat (s.count c) with
      | none => none
      | some a => RefineCells.cells P k (s.count c).toNat a.2 a.1 := by
  simp only [RefineCells.cells, if_pos hc, if_neg hnx, if_neg (not_not_intro hg), if_neg hne, hcs]
  unfold after
  split
  · split <;> (rename_i heq; simp only [heq])
  · rfl

/-- The temporaries an iteration sets. -/
abbrev iterIds : List ident := dense.id.«cell1» :: dense.id.«cell2» :: dense.id.«next» :: cellIds

theorem wp_cells {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s sF : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hlev : InInt C.P.level) (hprev : PTree.get dense.id.«prev» le = some (.Vint (ir ((0 : Nat) : Int))))
    (hrun : RefineCells.cells C.P (C.P.n + 1) 0 0 s = some sF)
    (hQ : ∀ le' m', Fix C le' → MemOk C m' sF → StT le' sF → Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«cell1» (ci 0 tint))) cellsLoop) Q empty_env le m := by
  have hn1 := hD.n_le
  have hn2 := hD.m_lt
  have hn0 := hD.n_pos
  have hn31 : C.P.n < 2147483648 := by omega
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c p k s₁, v = C.P.n + 1 - c ∧ c < 2147483648 ∧ p < C.P.n ∧
      RefineCells.cells C.P k c p s₁ = some sF ∧ Fix C le' ∧ MemOk C m' s₁ ∧ StT le' s₁ ∧ Inv C.P s₁ ∧
      PTree.get dense.id.«cell1» le' = some (.Vint (ir c)) ∧
      PTree.get dense.id.«prev» le' = some (.Vint (ir p))
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c, ∃ nx : Int, ∃ p k s₁, v = C.P.n + 1 - c ∧ c < C.P.n ∧ (c : Int) < nx ∧ InInt nx ∧
      p < C.P.n ∧ RefineCells.cells C.P k nx.toNat p s₁ = some sF ∧ Fix C le' ∧ MemOk C m' s₁ ∧
      StT le' s₁ ∧ Inv C.P s₁ ∧ PTree.get dense.id.«next» le' = some (.Vint (ir nx)) ∧
      PTree.get dense.id.«prev» le' = some (.Vint (ir p))
  wpseq
  apply wp_set_eval
  simp only [Exec.evalExpr]
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := C.P.n + 1)
    ⟨rfl, rfl, 0, 0, C.P.n + 1, s, rfl, by omega, hn0, hrun,
      Fix.frame hF (Frame.set' (Frame.refl iterIds le) (by decide) _),
      hM, ⟨by tget; exact hT.hint, by tget; exact hT.maxpos, by tget; exact hT.longcode⟩, hI, by tget; rfl,
      by tget; exact hprev⟩
  · rintro v t e' le' m' ⟨rfl, rfl, c, p, k, s₁, rfl, hc, hp, hcl, hF', hM', hT', hI', hc1, hpv⟩
    wpseq
    apply wp_if_eval
    simp only [Exec.evalExpr, hc1, hF'.n, typeof, cop]
    rw [ir_lt (a := (c : Int)) (b := (C.P.n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hcn : c < C.P.n
    · simp only [show ((c : Int) < C.P.n) by omega, decide_true, ite_true]
      apply wp_skip
      simp only [E0_append]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        rcases k with _ | k'
        · simp [RefineCells.cells, hcn] at hcl
        · exact ⟨k', rfl⟩
      -- next = count[cell1]
      wpseq
      apply wp_set_eval
      rw [eval_ix (e := empty_env) hM'.count hn31 hF'.count (a := tv dense.id.«cell1») (c := c) hcn hc1 rfl]
      simp only [I32, E0_append]
      have hnxI := hI'.count c
      have hcl0 := hcl
      simp only [RefineCells.cells, if_pos hcn] at hcl
      by_cases hle : s₁.count c ≤ (c : Int)
      · rw [if_pos hle] at hcl; cases hcl
      rw [if_neg hle] at hcl
      have hF1 : Fix C (PTree.set dense.id.«next» (.Vint (ir (s₁.count c))) le') :=
        Fix.frame hF' (Frame.set' (Frame.refl iterIds le') (by decide) _)
      apply wp_seq; simp only [seqPost, Post.after]
      refine wp_cellsPospLoad (C := C) (s := s₁) (x := dense.id.«cell1») (y := dense.id.«cell2») hF1 hM' hD
        (c := c) hcn (by tget; exact hc1) (v := s₁.posp c) rfl ?_
      intro hc2 hf2
      have hg : (c : Int) ≤ s₁.posp c ∧ s₁.posp c < C.P.n :=
        Classical.byContradiction fun hg => by rw [if_pos hg] at hcl; cases hcl
      rw [if_neg (not_not_intro hg)] at hcl
      rw [ir_posp hg] at hc2 hf2 ⊢
      have hce1 : c ≤ (s₁.posp c).toNat := by omega
      have hce2 : (s₁.posp c).toNat < C.P.n := by omega
      have hne := fun (s' : St) => cells_cell (k := k') (p := p) (s' := s') hcn hle hg
      revert hne
      generalize (s₁.posp c).toNat = c2 at hce1 hce2 hc2 hcl hf2 ⊢
      generalize PTree.set dense.id.«cell2» _ _ = le2 at hc2 hf2 ⊢
      intro hne
      simp only [E0_append]
      have hfr2 : Frame iterIds le' le2 := (Frame.set' (Frame.refl iterIds le') (by decide) _).trans (hf2.mono (by decide))
      have hF2 : Fix C le2 := Fix.frame hF' hfr2
      have hc1' : PTree.get dense.id.«cell1» le2 = some (.Vint (ir c)) := (hf2.get (by decide)).trans (by tget; exact hc1)
      have hnx2 : PTree.get dense.id.«next» le2 = some (.Vint (ir (s₁.count c))) := (hf2.get (by decide)).trans (by tget)
      have hpv2 : PTree.get dense.id.«prev» le2 = some (.Vint (ir p)) :=
        (hf2.get (by decide)).trans (by tget; exact hpv)
      have hT2 : StT le2 s₁ := ⟨(hf2.get (by decide)).trans (by tget; exact hT'.hint),
        (hf2.get (by decide)).trans (by tget; exact hT'.maxpos),
        (hf2.get (by decide)).trans (by tget; exact hT'.longcode)⟩
      wpseq
      apply wp_if_eval
      simp only [Exec.evalExpr, hc1', hc2, typeof, cop]
      rw [ir_eq (a := (c : Int)) (b := (c2 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases he : c = c2
      · subst he
        simp only [decide_true, ite_true, ite_true] at hcl ⊢
        wpseq
        apply wp_if_eval
        simp only [Exec.evalExpr, hc1', typeof, cop]
        rw [ir_eq (a := (c : Int)) (b := (0 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
        by_cases h0 : c = 0
        · subst h0
          simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hcl ⊢
          wpseq
          apply wp_continue
          exact ⟨rfl, rfl, 0, s₁.count 0, p, k', s₁, rfl, hcn, by omega, hnxI, hp, hcl, hF2, hM', hT2, hI',
            hnx2, hpv2⟩
        · simp only [show ¬ ((c : Int) = 0) by omega, decide_false, Bool.not_false,
            ite_true, if_neg h0] at hcl ⊢
          wpseq
          refine wp_storeI hM'.count hn31 hF2.count (a := tv dense.id.«prev») (c := p) hp hpv2 rfl
            (rhs := tv dense.id.«next») hnx2 rfl (fun m2 hst harr => ?_)
          have hM2 := hM'.setCount hp hst harr
          apply wp_continue
          refine ⟨rfl, rfl, c, s₁.count c, p, k', _, rfl, hcn, by omega, hnxI, hp, hcl, hF2, hM2, ⟨hT2.hint, hT2.maxpos, hT2.longcode⟩,
            ⟨hI'.ptn, hI'.last, hI'.lab, hI'.code, ?_⟩, hnx2, hpv2⟩
          intro j; simp only [RefineCells.upd]; split
          · exact hnxI
          · exact hI'.count j
      · simp only [show ¬ ((c : Int) = c2) by omega, decide_false, Bool.false_eq_true, ite_false,
          if_neg he] at hcl ⊢
        apply wp_skip
        simp only [E0_append]
        cases hcs : RefineCells.cell C.P c c2 s₁ with
        | none => rw [hcs] at hcl; cases hcl
        | some s₂ =>
          rw [hne s₂ he hcs] at hcl0
          cases ha : after C.P s₁ s₂ c c2 (s₁.count c) with
          | none => rw [ha] at hcl0; cases hcl0
          | some a =>
          rw [ha] at hcl0
          simp only at hcl0
          refine wp_cellBody hF2 hM' hD hT2 hI' hlev (by omega) hce2 hc1' hc2 hnx2 hnxI hcs ha ?_
          intro le3 m3 hf3 hM3 hT3 hI3 hp3 hpb3
          have hj : J (C.P.n + 1 - c) E0 empty_env le3 m3 :=
            ⟨rfl, rfl, c, s₁.count c, _, k', _, rfl, hcn, by omega, hnxI, hpb3, hcl0, Fix.frame hF2 hf3,
              hM3, hT3, hI3, (hf3.get (by decide)).trans hnx2, hp3⟩
          exact ⟨hj, hj⟩
    · simp only [show ¬ ((c : Int) < C.P.n) by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      obtain rfl := cells_done (by omega) hcl
      exact hQ le' m' hF' hM' hT'
  · rintro v t e' le' m' ⟨rfl, rfl, c, nx, p, k, s₁, rfl, hcn, hcx, hnxI, hp, hcl, hF', hM', hT', hI', hnx, hpv⟩
    wpseq
    apply wp_set_eval
    simp only [Exec.evalExpr, hnx]
    refine ⟨C.P.n + 1 - nx.toNat, by omega, rfl, rfl, nx.toNat, p, k, s₁, rfl, by omega, hp, hcl,
      Fix.frame hF' (Frame.set' (Frame.refl iterIds le') (by decide) _), hM',
      ⟨by tget; exact hT'.hint, by tget; exact hT'.maxpos, by tget; exact hT'.longcode⟩, hI', ?_,
      by tget; exact hpv⟩
    tget; congr 3; omega

end NautyVerified.Proofs.RefineCells
