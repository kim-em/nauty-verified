import NautyVerified.Proofs.RefineCells.Ends

/-!
# Relinking a split cell's fragments

`wp_tail`: `count[cell1] = next; prev = cell1;` and
`for (c1 = cell1; c1 <= cell2; c1 = c2 + 1) { c2 = posp[c1];
if (c1 != c2 && c1 != cell1) { count[c1] = next; count[prev] = c1; prev = c1; } }`
is the model's `relink`, where it is defined (each fragment end `posp[c1]` in `[c1, n)`).
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (Par St)

variable {xi : ExternalCalls}

/-- Enter sequences and skips. -/
macro "wpseq" : tactic => `(tactic| repeat (first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])))

/-- Read a temporary through `PTree.set`s. -/
macro "tget" : tactic => `(tactic| simp (disch := decide) only [temps_gso, temps_gss])

/-- `relink` keeps `prev` below `N`, and `count` in `int` range. -/
theorem relink_bounds (P : Par) (posp : Nat → Int) (cell1 cell2 : Nat) (next : Int) (N : Nat)
    (hN : N < 2147483648) (h2 : cell2 < N) (hnx : InInt next) :
    ∀ k c p (cnt : Nat → Int) r, p < N → (∀ j, InInt (cnt j)) →
      RefineCells.relink P posp cell1 cell2 next k c p cnt = some r →
      r.2 < N ∧ ∀ j, InInt (r.1 j)
  | 0, _, _, _, r, hp, hc, h => by
    simp only [RefineCells.relink, Option.some.injEq] at h; subst h; exact ⟨hp, hc⟩
  | k + 1, c, p, cnt, r, hp, hc, h => by
    simp only [RefineCells.relink] at h
    split at h
    · split at h
      · cases h
      · split at h
        · rename_i hg hcn
          refine relink_bounds P posp cell1 cell2 next N hN h2 hnx k _ _ _ r (by omega) ?_ h
          intro j
          simp only [RefineCells.upd]
          split
          · constructor <;> omega
          · split
            · exact hnx
            · exact hc j
        · exact relink_bounds P posp cell1 cell2 next N hN h2 hnx k _ _ _ r hp hc h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨hp, hc⟩

theorem relink_done (P : Par) (posp : Nat → Int) (cell1 cell2 : Nat) (next : Int) :
    ∀ k c p (cnt : Nat → Int), cell2 < c →
      RefineCells.relink P posp cell1 cell2 next k c p cnt = some (cnt, p)
  | 0, _, _, _, _ => rfl
  | k + 1, c, p, cnt, h => by simp only [RefineCells.relink, if_neg (show ¬ c ≤ cell2 by omega)]

/-- The temporaries `tailS` sets. -/
abbrev relinkIds : List ident := [dense.id.«prev», dense.id.«c1», dense.id.«c2», idOf 707]

theorem cast_bool (b : Bool) (m : mem) :
    Cfrontend.Cop.sem_cast (Val.of_bool b) tint tbool m = some (Val.of_bool b) := by
  cases b <;> rfl

/-- `tailS`: `count[cell1] = next; prev = cell1;` and the relinking loop. -/
theorem wp_tail {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {cell1 cell2 : Nat} (h12 : cell1 ≤ cell2) (h2 : cell2 < C.P.n)
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hc2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    {nx : Int} (hnx : PTree.get dense.id.«next» le = some (.Vint (ir nx)))
    {R : (Nat → Int) × Nat}
    (hR : RefineCells.relink C.P s.posp cell1 cell2 nx (cell2 + 1 - cell1) cell1 cell1
      (RefineCells.upd s.count cell1 nx) = some R)
    (hQ : ∀ le' m', Frame relinkIds le le' → MemOk C m' { s with count := R.1 } →
      PTree.get dense.id.«prev» le' = some (.Vint (ir (R.2 : Nat))) →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f tailS Q empty_env le m := by
  have hn1 := hD.n_le
  have hn2 := hD.m_lt
  have hn31 : C.P.n < 2147483648 := by omega
  simp only [tailS]
  wpseq
  refine wp_storeI hM.count hn31 hF.count (a := tv dense.id.«cell1») (c := cell1) (by omega) hc1 rfl
    (rhs := tv dense.id.«next») hnx rfl (fun m1 hst harr => ?_)
  have hM1 := hM.setCount (by omega) hst harr
  wpseq
  apply wp_set_eval
  simp only [Exec.evalExpr, hc1, E0_append]
  wpseq
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  rw [show PTree.get dense.id.«cell1» (PTree.set dense.id.«prev» (.Vint (ir cell1)) le) =
    some (.Vint (ir cell1)) by tget; exact hc1]
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c k p cnt, v = cell2 + 1 - c ∧ cell1 ≤ c ∧ c ≤ C.P.n ∧ cell2 + 1 - c ≤ k ∧
      p < C.P.n ∧ RefineCells.relink C.P s.posp cell1 cell2 nx k c p cnt = some R ∧
      PTree.get dense.id.«c1» le' = some (.Vint (ir c)) ∧
      PTree.get dense.id.«prev» le' = some (.Vint (ir p)) ∧ Frame relinkIds le le' ∧
      MemOk C m' { s with count := cnt }
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c q k p cnt, v = cell2 + 1 - c ∧ cell1 ≤ c ∧ c ≤ cell2 ∧ c ≤ q ∧ q < C.P.n ∧
      cell2 - q ≤ k ∧ p < C.P.n ∧ RefineCells.relink C.P s.posp cell1 cell2 nx k (q + 1) p cnt = some R ∧
      PTree.get dense.id.«c2» le' = some (.Vint (ir q)) ∧
      PTree.get dense.id.«prev» le' = some (.Vint (ir p)) ∧ Frame relinkIds le le' ∧
      MemOk C m' { s with count := cnt }
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := cell2 + 1 - cell1)
    ⟨rfl, rfl, cell1, cell2 + 1 - cell1, cell1, _, rfl, Nat.le_refl _, by omega, Nat.le_refl _,
      by omega, hR, by tget, by tget,
      Frame.set' (Frame.set' (Frame.refl _ _) (by decide) _) (by decide) _, hM1⟩
  · rintro v t e' le' m' ⟨rfl, rfl, c, k, p, cnt, rfl, hc, hcn, hk, hp, hrl, hxc, hxp, hfr, hM'⟩
    have hF' := hF.frame hfr
    have hc2' : PTree.get dense.id.«cell2» le' = some (.Vint (ir cell2)) :=
      (hfr.get (by decide)).trans hc2
    wpseq
    apply wp_if_eval
    simp only [Exec.evalExpr, hxc, hc2', typeof, cop]
    rw [ir_lt (a := (cell2 : Int)) (b := (c : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hce : c ≤ cell2
    · rw [ite_eq_left (by simp; omega)]
      apply wp_skip
      simp only [E0_append]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [RefineCells.relink, if_pos hce] at hrl
      apply wp_seq; simp only [seqPost, Post.after]
      refine wp_cellsPospLoad (C := C) (s := { s with count := cnt }) (x := dense.id.«c1»)
        (y := dense.id.«c2») hF' hM' hD (c := c) (by omega) hxc (v := s.posp c) rfl ?_
      intro hq3 hf1
      have hg : (c : Int) ≤ s.posp c ∧ s.posp c < C.P.n :=
        Classical.byContradiction fun hg => by rw [if_pos hg] at hrl; cases hrl
      rw [if_neg (not_not_intro hg)] at hrl
      rw [ir_posp hg] at hq3 hf1 ⊢
      have hq1 : c ≤ (s.posp c).toNat := by omega
      have hq2 : (s.posp c).toNat < C.P.n := by omega
      generalize (s.posp c).toNat = q at hq1 hq2 hq3 hrl hf1 ⊢
      generalize PTree.set dense.id.«c2» _ le' = le1 at hq3 hf1 ⊢
      have hxc1 : PTree.get dense.id.«c1» le1 = some (.Vint (ir c)) := (hf1.get (by decide)).trans hxc
      have hxp1 : PTree.get dense.id.«prev» le1 = some (.Vint (ir p)) := (hf1.get (by decide)).trans hxp
      have hcl1 : PTree.get dense.id.«cell1» le1 = some (.Vint (ir cell1)) :=
        (hf1.get (by decide)).trans ((hfr.get (by decide)).trans hc1)
      have hfr1 : Frame relinkIds le le1 := hfr.trans (hf1.mono (by decide))
      simp only [E0_append]
      wpseq
      apply wp_if_eval
      simp only [Exec.evalExpr, hxc1, hq3, typeof, cop]
      rw [ir_eq (a := (c : Int)) (b := (q : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hcq : c = q
      · subst hcq
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
        apply wp_set_eval
        simp only [Exec.evalExpr, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof]
        rw [show Cfrontend.Cop.bool_val (.Vint (Lib.Integers.Int.repr (zOfInt 0))) tint m' = some false
          from rfl]
        simp only [Bool.false_eq_true, ite_false]
        apply wp_skip
        simp only [E0_append]
        rw [if_neg (by omega)] at hrl
        exact ⟨rfl, rfl, c, c, k', p, cnt, rfl, hc, hce, Nat.le_refl _, hq2, by omega, hp, hrl,
          by tget; exact hq3, by tget; exact hxp1,
          Frame.set' hfr1 (by decide) _, hM'⟩
      · simp only [show ¬ ((c : Int) = q) by omega, decide_false, Bool.not_false, ite_true]
        wpseq
        apply wp_set_eval
        simp only [Exec.evalExpr, hxc1, hcl1, typeof, cop]
        rw [ir_eq (a := (c : Int)) (b := (cell1 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
        simp only [cast_bool, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, cop]
        by_cases hc1e : c = cell1
        · subst hc1e
          simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
          apply wp_skip
          simp only [E0_append]
          rw [if_neg (by omega)] at hrl
          exact ⟨rfl, rfl, c, q, k', p, cnt, rfl, hc, hce, hq1, hq2, by omega, hp, hrl,
            by tget; exact hq3, by tget; exact hxp1, Frame.set' hfr1 (by decide) _, hM'⟩
        · simp only [show ¬ ((c : Int) = cell1) by omega, decide_false, Bool.not_false, ite_true]
          rw [if_pos ⟨hcq, hc1e⟩] at hrl
          have hF1 : Fix C (PTree.set (idOf 707) (Val.of_bool true) le1) :=
            hF.frame (Frame.set' hfr1 (by decide) _)
          have hxc7 : PTree.get dense.id.«c1» (PTree.set (idOf 707) (Val.of_bool true) le1) =
              some (.Vint (ir c)) := by tget; exact hxc1
          have hxp7 : PTree.get dense.id.«prev» (PTree.set (idOf 707) (Val.of_bool true) le1) =
              some (.Vint (ir p)) := by tget; exact hxp1
          have hnx7 : PTree.get dense.id.«next» (PTree.set (idOf 707) (Val.of_bool true) le1) =
              some (.Vint (ir nx)) := by tget; exact (hfr1.get (by decide)).trans hnx
          wpseq
          refine wp_storeI hM'.count hn31 hF1.count (a := tv dense.id.«c1») (c := c) (by omega)
            hxc7 rfl (rhs := tv dense.id.«next») hnx7 rfl (fun m2 hst2 harr2 => ?_)
          have hM2 := hM'.setCount (by omega) hst2 harr2
          wpseq
          refine wp_storeI hM2.count hn31 hF1.count (a := tv dense.id.«prev») (c := p) hp
            hxp7 rfl (rhs := tv dense.id.«c1») (x := (c : Int)) hxc7 rfl (fun m3 hst3 harr3 => ?_)
          have hM3 := hM2.setCount hp hst3 harr3
          wpseq
          apply wp_set_eval
          simp only [Exec.evalExpr, E0_append]
          rw [show PTree.get dense.id.«c1» (PTree.set (idOf 707) (Val.of_bool true) le1) =
            some (.Vint (ir c)) by tget; exact hxc1]
          exact ⟨rfl, rfl, c, q, k', c, _, rfl, hc, hce, hq1, hq2, by omega, by omega, hrl,
            by tget; exact hq3, by tget,
            Frame.set' (Frame.set' hfr1 (by decide) _) (by decide) _, hM3⟩
    · rw [ite_eq_right (by simp; omega)]
      apply wp_break
      rw [relink_done _ _ _ _ _ _ _ _ _ (by omega)] at hrl
      obtain rfl := Option.some.inj hrl
      exact hQ le' m' hfr hM' hxp
  · rintro v t e' le' m' ⟨rfl, rfl, c, q, k, p, cnt, rfl, hc, hce, hcq, hq, hk, hp, hrl, hxq, hxp, hfr, hM'⟩
    wpseq
    apply wp_set_eval
    simp only [Exec.evalExpr, hxq, typeof, cop, ir_add]
    refine ⟨cell2 + 1 - (q + 1), by omega, by simp, rfl, q + 1, k, p, cnt, rfl, by omega, by omega,
      by omega, hp, hrl, ?_, by tget; exact hxp, Frame.set' hfr (by decide) _, hM'⟩
    tget; push_cast; rfl

end NautyVerified.Proofs.RefineCells
