import NautyVerified.Proofs.RefineCells.Temps

/-!
# The cell's end and the active-set fix

`wp_endLoop`: `for (y = x; ptn[y] > level; ++y) {}` is the model's `cellEnd`
(`wp_cellEnd` for `cell2`). `wp_fix`: `if (!ISELEMENT(active, cell1)) { ADDELEMENT(active, cell1);
DELELEMENT(active, maxpos); }`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (Par St Scan bit mash)

variable {xi : ExternalCalls}

/-- The model's `cellEnd` from `j < n` stops at the first `ptn` at most `level`. -/
theorem ends_cellEnd_spec (ptn : Nat → Int) (level : Int) (N : Nat) (hlast : ptn (N - 1) ≤ level) :
    ∀ k j, j < N → k = N - j →
      j ≤ NautyVerified.RefineCells.cellEnd ptn level k j ∧ NautyVerified.RefineCells.cellEnd ptn level k j < N ∧
      ptn (NautyVerified.RefineCells.cellEnd ptn level k j) ≤ level ∧
      ∀ i, j ≤ i → i < NautyVerified.RefineCells.cellEnd ptn level k j → level < ptn i := by
  intro k
  induction k with
  | zero => intro j hj hk; omega
  | succ k ih =>
    intro j hj hk
    simp only [NautyVerified.RefineCells.cellEnd]
    by_cases hp : ptn j > level
    · simp only [hp, ↓reduceIte]
      have hj1 : j + 1 < N := by
        rcases Nat.lt_or_ge (j + 1) N with h | h
        · exact h
        · exfalso; have : j = N - 1 := by omega
          subst this; omega
      obtain ⟨a, b, c, d⟩ := ih (j + 1) hj1 (by omega)
      refine ⟨by omega, b, c, fun i hi1 hi2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hi1 with h | h
      · subst h; exact hp
      · exact d i h hi2
    · simp only [hp, ↓reduceIte]
      exact ⟨Nat.le_refl _, hj, by omega, fun i h1 h2 => by omega⟩

theorem wp_endLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    {x y : ident} (hxy : x ≠ y) (hy : y ∉ fixIds)
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    (hptn : ∀ j, InInt (s.ptn j)) (hlast : s.ptn (C.P.n - 1) ≤ C.P.level)
    (hlev : InInt C.P.level)
    {cell1 : Nat} (h1 : cell1 < C.P.n)
    (hc1 : PTree.get x le = some (.Vint (ir cell1)))
    (hQ : ∀ le', Frame [y] le le' →
      cell1 ≤ NautyVerified.RefineCells.cellEnd s.ptn C.P.level (C.P.n - cell1) cell1 →
      NautyVerified.RefineCells.cellEnd s.ptn C.P.level (C.P.n - cell1) cell1 < C.P.n →
      PTree.get y le' =
        some (.Vint (ir (NautyVerified.RefineCells.cellEnd s.ptn C.P.level (C.P.n - cell1) cell1 : Nat))) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (.Ssequence (sk (.Sset y (tv x))) (endLoop y)) Q empty_env le m := by
  obtain ⟨hce, hen, hstop, hgo⟩ := ends_cellEnd_spec s.ptn C.P.level C.P.n hlast _ cell1 h1 rfl
  generalize NautyVerified.RefineCells.cellEnd s.ptn C.P.level (C.P.n - cell1) cell1 = en at hce hen hstop hgo hQ
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hfx : ∀ z ∈ fixIds, z ∉ [y] := fun z hz h => hy (by simp at h; subst h; exact hz)
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧ e' = empty_env ∧
    m' = m ∧ ∃ j, cell1 ≤ j ∧ j ≤ en ∧ v = en - j ∧ PTree.get y le' = some (.Vint (ir j)) ∧
      Frame [y] le le'
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hc1, E0_append]
  refine wp_loop (I := I) (J := fun v t e' le' m' => ∃ v', v' < v ∧ I (v' + 1) t e' le' m'
      ∧ True) ?_ ?_ (n := en - cell1)
    ⟨rfl, rfl, rfl, cell1, Nat.le_refl _, hce, rfl, temps_gss _ _ _,
      fun z hz => temps_gso _ _ (by simpa using hz)⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj1, hj2, rfl, hxj, ho⟩
    have hF' := hF.frame ho hfx
    wp_step; wp_step; wp_step
    apply wp_if_eval
    have hpe := eval_ix (e := empty_env) hM.ptn hn hF'.ptn (a := tv y)
      (c := j) (by omega) hxj rfl
    rw [Exec.evalExpr, hpe, show Exec.evalExpr ge empty_env le' _ (tv dense.id.«level») = _ from hF'.level]
    simp only [I32, typeof, cop]
    rw [ir_lt hlev (hptn j)]
    by_cases hend : j = en
    · subst hend
      rw [ite_eq_right (by simp; omega)]
      apply wp_break
      exact hQ le' ho hce hen hxj
    · have hgt := hgo j hj1 (by omega)
      rw [ite_eq_left (by simpa using hgt)]
      apply wp_skip
      apply wp_skip
      exact ⟨en - (j + 1), by omega, ⟨by simp, rfl, rfl, j, hj1, hj2, by omega, hxj, ho⟩, True.intro⟩
  · rintro v t e' le' m' ⟨v', hv', ⟨rfl, rfl, rfl, j, hj1, hj2, hv, hxj, ho⟩, -⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hxj, typeof, cop, ir_add]
    refine ⟨en - (j + 1), by omega, by simp, rfl, rfl, j + 1, by omega, by omega, rfl, ?_, ?_⟩
    · rw [temps_gss]; push_cast; rfl
    · exact ho.set' (by simp) _

theorem wp_cellEnd {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    (hptn : ∀ j, InInt (s.ptn j)) (hlast : s.ptn (C.P.n - 1) ≤ C.P.level)
    (hlev : InInt C.P.level)
    {cell1 : Nat} (h1 : cell1 < C.P.n)
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hQ : ∀ le', Frame [dense.id.«cell2»] le le' →
      cell1 ≤ NautyVerified.RefineCells.cellEnd s.ptn C.P.level (C.P.n - cell1) cell1 →
      NautyVerified.RefineCells.cellEnd s.ptn C.P.level (C.P.n - cell1) cell1 < C.P.n →
      PTree.get dense.id.«cell2» le' =
        some (.Vint (ir (NautyVerified.RefineCells.cellEnd s.ptn C.P.level (C.P.n - cell1) cell1 : Nat))) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«cell2» (tv dense.id.«cell1»))) (endLoop dense.id.«cell2»))
      Q empty_env le m :=
  wp_endLoop (by decide) (by decide) hF hM hD hptn hlast hlev h1 hc1 hQ

theorem wp_fix {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {cell1 : Nat} (h1 : cell1 < C.P.n) (hmp : 0 ≤ s.maxpos ∧ s.maxpos < C.P.n)
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hmp' : PTree.get dense.id.«maxpos» le = some (.Vint (ir s.maxpos)))
    (hQ : ∀ m', MemOk C m' { s with active :=
        (if RefineCells.isElt s.active cell1 = true then s.active
        else RefineCells.delElt (RefineCells.addElt s.active cell1) s.maxpos.toNat) } →
      Q.normal E0 empty_env le m') :
    Wp xi ge f (sk fixS) Q empty_env le m := by
  have hm : C.P.m < 2147483648 := by have := hD.m_lt; omega
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hw1 : cell1 / 64 < C.P.m := by have := hD.n_le; omega
  have hmpn : s.maxpos.toNat < C.P.n := by omega
  have hw2 : s.maxpos.toNat / 64 < C.P.m := by have := hD.n_le; omega
  have hmp2 : PTree.get dense.id.«maxpos» le = some (.Vint (ir (s.maxpos.toNat : Nat))) := by
    rw [hmp']; congr 3; omega
  have ha1 : ∀ m', Exec.evalExpr ge empty_env le m' (tv dense.id.«cell1») = some (.Vint (ir cell1)) :=
    fun _ => hc1
  have ha2 : ∀ m', Exec.evalExpr ge empty_env le m' (tv dense.id.«maxpos») =
      some (.Vint (ir (s.maxpos.toNat : Nat))) := fun _ => hmp2
  wp_step; wp_step
  apply wp_ifNotA hM.act hm hF.act hw1 (by omega) (ha1 _) rfl
  by_cases hel : NautyVerified.RefineCells.isElt s.active cell1 = true
  · simp only [hel, ↓reduceIte]
    apply wp_skip
    apply hQ
    simp only [hel, ↓reduceIte]
    exact hM
  · simp only [hel, Bool.false_eq_true, ↓reduceIte]
    wp_step; wp_step; wp_step
    refine wp_storeA hM.act hm hF.act hw1 (by omega) (ha1 _) rfl
      (eval_orA hM.act hm hF.act hw1 (by omega) (ha1 _) rfl) rfl ?_
    intro m1 hst1 harr1
    have hM1 := hM.setAct hw1 hst1 harr1
    simp only [E0_append]
    wp_step; wp_step
    refine wp_storeA hM1.act hm hF.act hw2 (by omega) (ha2 _) rfl
      (eval_andnA hM1.act hm hF.act hw2 (by omega) (ha2 _) rfl) rfl ?_
    intro m2 hst2 harr2
    have hM2 := hM1.setAct hw2 hst2 harr2
    apply hQ
    simp only [hel, Bool.false_eq_true, ↓reduceIte]
    exact hM2

end NautyVerified.Proofs.RefineCells
