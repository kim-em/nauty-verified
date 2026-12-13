import NautyVerified.Proofs.RefineCells.Temps

/-!
# The cell's end and the active-set fix

`wp_cellsPospLoad`: `y = posp[x]` reads a cell's end from `posp`. `wp_fix`: `if (!ISELEMENT(active, cell1)) { ADDELEMENT(active, cell1);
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

/-- `y = posp[x]`: a cell's end, read from `posp`. -/
theorem wp_cellsPospLoad {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    {x y : ident} (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {c : Nat} (hc : c < C.P.n) (hx : PTree.get x le = some (.Vint (ir c))) {v : Int}
    (hv : s.posp c = v)
    (hQ : PTree.get y (PTree.set y (.Vint (ir v)) le) = some (.Vint (ir v)) →
      Frame [y] le (PTree.set y (.Vint (ir v)) le) →
      Q.normal E0 empty_env (PTree.set y (.Vint (ir v)) le) m) :
    Wp xi ge f (sk (.Sset y (ix dense.id.«posp» (tv x)))) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  subst hv
  wp_step; wp_step
  apply wp_set_eval
  rw [eval_ix (e := empty_env) hM.posp hn hF.posp (a := tv x) (c := c) hc hx rfl]
  simp only [I32, E0_append]
  exact hQ (temps_gss _ _ _) ((Frame.refl _ _).set' (by simp) _)

/-- A cell end the model accepts, `c ≤ e < n`, as the `Nat` the C compares. -/
theorem ir_posp {c n : Nat} {e : Int} (h : (c : Int) ≤ e ∧ e < n) : ir e = ir (e.toNat : Nat) := by
  congr 1; omega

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
