import NautyVerified.Proofs.Sparse.RefineSg.C.TrivCell
import NautyVerified.Proofs.Sparse.RefineSg.C.NtFacts

/-!
# The nontrivial division's loops, before the sort

`wp_sameRun` (`sameRun`), `wp_divScan` (`divScan`), `wp_cstLoop` (`setRun`), and the
evaluation helpers the division's proofs share.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base)

variable {xi : ExternalCalls}

/-- A trivial conjunct (`rfl`, or `True` after `simp`). -/
macro "tr" : tactic => `(tactic| first | rfl | trivial | simp)

/-- Loops whose traces are empty, in the empty environment. -/
theorem wp_loopE {f : function} {body iter : statement} {Q : Post} {I J : Nat → temp_env → mem → Prop}
    (hbody : ∀ n le m, I n le m → Wp xi sge f body
      { normal := fun t e le' m' => t = E0 ∧ e = empty_env ∧ J n le' m',
        cont := fun t e le' m' => t = E0 ∧ e = empty_env ∧ J n le' m',
        brk := fun t e le' m' => t = E0 ∧ e = empty_env ∧ Q.normal E0 empty_env le' m',
        ret := fun _ _ _ => False } empty_env le m)
    (hiter : ∀ n le m, J n le m → Wp xi sge f iter
      { normal := fun t e le' m' => t = E0 ∧ e = empty_env ∧ ∃ n' < n, I n' le' m',
        brk := fun t e le' m' => t = E0 ∧ e = empty_env ∧ Q.normal E0 empty_env le' m',
        ret := fun _ _ _ => False } empty_env le m)
    {n : Nat} {le : temp_env} {m : mem} (h : I n le m) : Wp xi sge f (.Sloop body iter) Q empty_env le m := by
  refine wp_loop (I := fun n t e le m => t = E0 ∧ e = empty_env ∧ I n le m)
    (J := fun n t e le m => t = E0 ∧ e = empty_env ∧ J n le m) ?_ ?_ (n := n) ⟨rfl, rfl, h⟩
  · rintro n t e le m ⟨rfl, rfl, hI⟩
    refine wp_conseq ?_ ?_ ?_ ?_ (hbody n le m hI)
    · rintro t e le m ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, h⟩
    · rintro t e le m ⟨rfl, rfl, h⟩; exact h
    · rintro t e le m ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, h⟩
    · intro t v m h; exact h.elim
  · rintro n t e le m ⟨rfl, rfl, hJ⟩
    refine wp_conseq ?_ ?_ ?_ ?_ (hiter n le m hJ)
    · rintro t e le m ⟨rfl, rfl, n', h1, h2⟩; exact ⟨n', h1, rfl, rfl, h2⟩
    · rintro t e le m ⟨rfl, rfl, h⟩; exact h
    · intro t e le m h; exact h
    · intro t v m h; exact h.elim

/-- `lab[a]`. -/
theorem eval_labI {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) {a : expr} {c : Nat} (hc : c < C.P.n)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr sge e le m (ix sparse.id.«lab» a) = some (.Vint (ir (s.lab c))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  rw [eval_ix hM.lab hn hF.lab hc ha hty]

/-- `hits[lab[a]]`. -/
theorem eval_hitsLab {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) {a : expr} {c : Nat} (hc : c < C.P.n)
    (hl : 0 ≤ s.lab c ∧ s.lab c < C.P.n)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr sge e le m (ix sparse.id.«hits» (ix sparse.id.«lab» a)) =
      some (.Vint (ir (s.hits (s.lab c).toNat))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hl' : (((s.lab c).toNat : Nat) : Int) = s.lab c := Int.toNat_of_nonneg hl.1
  rw [eval_ix hM.hits hn hF.hits (c := (s.lab c).toNat) (by omega)
    (by rw [eval_labI hF hM hD hc ha hty, hl']) rfl]

/-- `hits[a]`. -/
theorem eval_hitsI {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) {a : expr} {c : Nat} (hc : c < C.P.n)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr sge e le m (ix sparse.id.«hits» a) = some (.Vint (ir (s.hits c))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  rw [eval_ix hM.hits hn hF.hits hc ha hty]

/-- `ptn[a]`. -/
theorem eval_ptnI {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) {a : expr} {c : Nat} (hc : c < C.P.n)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr sge e le m (ix sparse.id.«ptn» a) = some (.Vint (ir (s.ptn c))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  rw [eval_ix hM.ptn hn hF.ptn hc ha hty]

theorem eval_tv {e : env} {le : temp_env} {m : mem} {x : ident} {v : val} (h : PTree.get x le = some v) :
    Exec.evalExpr sge e le m (tv x) = some v := by
  simp only [Exec.evalExpr, h]

theorem eval_sub1 {e : env} {le : temp_env} {m : mem} {x : ident} {c : Nat} (hk : 1 ≤ c)
    (h : PTree.get x le = some (.Vint (ir c))) :
    Exec.evalExpr sge e le m (.Ebinop .Osub (tv x) (ci 1 tint) tint) = some (.Vint (ir ((c - 1 : Nat) : Int))) := by
  simp only [Exec.evalExpr, h, typeof, cop, ir_sub]
  rw [show (c : Int) - 1 = ((c - 1 : Nat) : Int) by omega]

theorem eval_add1 {e : env} {le : temp_env} {m : mem} {x : ident} {c : Nat}
    (h : PTree.get x le = some (.Vint (ir c))) :
    Exec.evalExpr sge e le m (.Ebinop .Oadd (tv x) (ci 1 tint) tint) = some (.Vint (ir ((c + 1 : Nat) : Int))) := by
  simp only [Exec.evalExpr, h, typeof, cop, ir_add]
  rw [show (c : Int) + 1 = ((c + 1 : Nat) : Int) by omega]

theorem eval_addv {e : env} {le : temp_env} {m : mem} {x y : ident} {c d : Nat}
    (h1 : PTree.get x le = some (.Vint (ir c))) (h2 : PTree.get y le = some (.Vint (ir d))) :
    Exec.evalExpr sge e le m (.Ebinop .Oadd (tv x) (tv y) tint) = some (.Vint (ir ((c + d : Nat) : Int))) := by
  simp only [Exec.evalExpr, h1, h2, typeof, cop, ir_add]
  rw [show (c : Int) + d = ((c + d : Nat) : Int) by omega]

/-- `while (ptn[v2-1] > level && hits[lab[v2]] == w1) ++v2;` -/
theorem wp_sameRun {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) {v1 : Nat} (hv1 : v1 < C.P.n)
    {w1 : Int} (hw1 : InInt w1)
    (hv2t : PTree.get sparse.id.«v2» le = some (.Vint (ir ((v1 + 1 : Nat) : Int))))
    (hw1t : PTree.get sparse.id.«w1» le = some (.Vint (ir w1)))
    (hQ : ∀ le', Frame [sparse.id.«v2», idOf 727] le le' →
      PTree.get sparse.id.«v2» le' =
        some (.Vint (ir ((Sparse.RefineSg.sameRun C.P s.lab s.ptn s.hits w1 (C.P.n - v1) (v1 + 1) : Nat) : Int))) →
      Q.normal E0 empty_env le' m) :
    Wp xi sge f sameRunLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.sameRun C.P s.lab s.ptn s.hits w1 (C.P.n - v1) (v1 + 1) = R at hQ
  have hlast := hI.last
  refine wp_loopE (I := fun w le' m' => m' = m ∧ ∃ v g, v1 + 1 ≤ v ∧ v ≤ C.P.n ∧ C.P.n - v < g ∧ w = C.P.n - v ∧
      Sparse.RefineSg.sameRun C.P s.lab s.ptn s.hits w1 g v = R ∧
      PTree.get sparse.id.«v2» le' = some (.Vint (ir (v : Int))) ∧ Frame [sparse.id.«v2», idOf 727] le le')
    (J := fun w le' m' => m' = m ∧ ∃ v g, v1 + 1 ≤ v ∧ v ≤ C.P.n ∧ C.P.n - v < g ∧ C.P.n - v < w ∧
      Sparse.RefineSg.sameRun C.P s.lab s.ptn s.hits w1 g v = R ∧
      PTree.get sparse.id.«v2» le' = some (.Vint (ir (v : Int))) ∧ Frame [sparse.id.«v2», idOf 727] le le')
    ?_ ?_ (n := C.P.n - (v1 + 1)) ⟨rfl, v1 + 1, C.P.n - v1, Nat.le_refl _, by omega, by omega, rfl, hR, hv2t,
      Frame.refl _ _⟩
  · rintro w le' m' ⟨rfl, v, g, h1, h2, hg, rfl, hrun, hvt, hfr⟩
    have hF' := hF.frame hfr
    have hw1' : PTree.get sparse.id.«w1» le' = some (.Vint (ir w1)) := by rw [hfr _ (by decide), hw1t]
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [Sparse.RefineSg.sameRun] at hrun
    adv
    apply wp_if_eval
    rw [Exec.evalExpr, eval_ptnI hF' hM hD (c := v - 1) (by omega) (eval_sub1 (by omega) hvt) rfl,
      eval_tv hF'.level]
    simp only [typeof, cop]
    rw [ir_lt hD.lev (hI.ptn _)]
    by_cases hp : C.P.level < s.ptn (v - 1)
    · have hvn : v < C.P.n := by
        rcases Nat.lt_or_ge v C.P.n with e | e
        · exact e
        · have : v = C.P.n := by omega
          subst this; omega
      simp only [hp, decide_true, ite_true]
      adv
      apply wp_set_eval
      have hl := hI.lab v hvn
      rw [Exec.evalExpr, Exec.evalExpr, eval_hitsLab hF' hM hD hvn hl (eval_tv hvt) rfl, eval_tv hw1']
      simp only [typeof, cop]
      rw [ir_eq (hI.hits _) hw1, cast_bool]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool]
      by_cases he : s.hits (s.lab v).toNat = w1
      · simp only [he, decide_true, ite_true]
        rw [if_pos ⟨hp, he⟩] at hrun
        apply wp_skip
        dsimp only
        adv
        apply wp_set_eval
        simp only [Exec.evalExpr]
        rw [show PTree.get sparse.id.«v2» _ = some (.Vint (ir v)) by tget; exact hvt]
        simp only [typeof, cop, ir_add]
        refine ⟨by tr, by tr, by tr, v + 1, g, by omega, by omega, by omega, by omega, hrun, ?_,
          Frame.set' (Frame.set' hfr (by simp) _) (by simp) _⟩
        rw [temps_gss]; push_cast; rfl
      · simp only [he, decide_false, Bool.false_eq_true, ite_false]
        rw [if_neg (fun h => he h.2)] at hrun
        apply wp_break
        refine ⟨rfl, rfl, hQ _ (Frame.set' hfr (by simp) _) ?_⟩
        rw [← hrun]; tget; exact hvt
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false]
      rw [if_neg (fun h => hp h.1)] at hrun
      apply wp_set_eval
      simp only [Exec.evalExpr]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
      apply wp_break
      refine ⟨rfl, rfl, hQ _ (Frame.set' hfr (by simp) _) ?_⟩
      rw [← hrun]; tget; exact hvt
  · rintro w le' m' ⟨rfl, v, g, h1, h2, hg, hw, hrun, hvt, hfr⟩
    apply wp_skip
    exact ⟨rfl, rfl, C.P.n - v, hw, rfl, v, g, h1, h2, hg, rfl, hrun, hvt, hfr⟩

/-- `lab[a] = rhs`. -/
theorem wp_labStore {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {a rhs : expr} {c : Nat} (hc : c < C.P.n) {x : Int}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hr : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', MemOk C m' { s with lab := Sparse.RefineSg.upd s.lab c x } → Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix sparse.id.«lab» a) rhs) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  exact wp_storeI hM.lab hn hF.lab hc ha hty hr hrty fun m' hst harr => hQ m' (hM.setLab hc hst harr)

/-- `cst[a] = rhs`. -/
theorem wp_cstStoreA {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {a rhs : expr} {c : Nat} (hc : c < C.P.n) {x : Int}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hr : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', MemOk C m' { s with cst := Sparse.RefineSg.upd s.cst c x } → Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix sparse.id.«cst» a) rhs) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  exact wp_storeI hM.cst hn hF.cst hc ha hty hr hrty fun m' hst harr => hQ m' (hM.setCst hc hst harr)

/-- `ptn[a] = rhs`. -/
theorem wp_ptnStore {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {a rhs : expr} {c : Nat} (hc : c < C.P.n) {x : Int}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hr : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', MemOk C m' { s with ptn := Sparse.RefineSg.upd s.ptn c x } → Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix sparse.id.«ptn» a) rhs) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  exact wp_storeI hM.ptn hn hF.ptn hc ha hty hr hrty fun m' hst harr => hQ m' (hM.setPtn hc hst harr)

/-- `act[a] = rhs`. -/
theorem wp_actStore {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {a rhs : expr} {c : Nat} (hc : c < C.P.n) {x : Int}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hr : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', MemOk C m' { s with act := Sparse.RefineSg.upd s.act c x } → Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix sparse.id.«act» a) rhs) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  exact wp_storeI hM.aq hn hF.aq hc ha hty hr hrty fun m' hst harr => hQ m' (hM.setAq hc hst harr)

/-- `x = y`. -/
theorem wp_setv {f : function} {Q : Post} {le : temp_env} {m : mem} {x y : ident} {v : val}
    (hy : PTree.get y le = some v) (hQ : Q.normal E0 empty_env (PTree.set x v le) m) :
    Wp xi sge f (.Sset x (tv y)) Q empty_env le m := by
  apply wp_set_eval
  simp only [Exec.evalExpr, hy]
  exact hQ

/-- `x = x + 1`. -/
theorem wp_inc {f : function} {Q : Post} {le : temp_env} {m : mem} {x : ident} {c : Int}
    (hx : PTree.get x le = some (.Vint (ir c)))
    (hQ : Q.normal E0 empty_env (PTree.set x (.Vint (ir (c + 1))) le) m) :
    Wp xi sge f (.Sset x (.Ebinop .Oadd (tv x) (ci 1 tint) tint)) Q empty_env le m := by
  apply wp_set_eval
  simp only [Exec.evalExpr, hx, typeof, cop, ir_add]
  exact hQ

/-- `++x`. -/
theorem wp_incr {f : function} {Q : Post} {le : temp_env} {m : mem} {x : ident} {c : Int}
    (hx : PTree.get x le = some (.Vint (ir c)))
    (hQ : Q.normal E0 empty_env (PTree.set x (.Vint (ir (c + 1))) le) m) :
    Wp xi sge f (incr x) Q empty_env le m := by
  adv
  apply wp_set_eval
  simp only [Exec.evalExpr, hx, typeof, cop, ir_add]
  exact hQ

/-- The division's state in the temporaries. -/
structure DivT (le : temp_env) (d : Sparse.RefineSg.Div) : Prop where
  v1 : PTree.get sparse.id.«v1» le = some (.Vint (ir (d.v1 : Int)))
  v2 : PTree.get sparse.id.«v2» le = some (.Vint (ir (d.v2 : Int)))
  v3 : PTree.get sparse.id.«v3» le = some (.Vint (ir (d.v3 : Int)))
  w1 : PTree.get sparse.id.«w1» le = some (.Vint (ir d.w1))
  w2 : PTree.get sparse.id.«w2» le = some (.Vint (ir d.w2))

abbrev dsIds : List ident :=
  [sparse.id.«lj», sparse.id.«w3», sparse.id.«v2», sparse.id.«v3», sparse.id.«w1», sparse.id.«w2»,
   sparse.id.«j», idOf 729]

/-- The division's scan. -/
theorem wp_divScan {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) (hI : Inv C.P s) {v1 j0 : Nat} {d0 : Sparse.RefineSg.Div}
    (hM : MemOk C m { s with lab := d0.lab }) (hj0 : j0 < C.P.n) (hd0 : DivOK C.P.n v1 j0 d0)
    (hjt : PTree.get sparse.id.«j» le = some (.Vint (ir (j0 : Int)))) (hT : DivT le d0)
    (hQ : ∀ le' m', Frame dsIds le le' →
      DivT le' (Sparse.RefineSg.divScan C.P s.ptn s.hits (C.P.n - j0) j0 d0).1 →
      PTree.get sparse.id.«j» le' =
        some (.Vint (ir ((Sparse.RefineSg.divScan C.P s.ptn s.hits (C.P.n - j0) j0 d0).2 : Int))) →
      MemOk C m' { s with lab := (Sparse.RefineSg.divScan C.P s.ptn s.hits (C.P.n - j0) j0 d0).1.lab } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f divScanLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.divScan C.P s.ptn s.hits (C.P.n - j0) j0 d0 = R at hQ
  refine wp_loopE
    (I := fun w le' m' => ∃ j g d, j < C.P.n ∧ C.P.n - j ≤ g ∧ w = C.P.n - j ∧ DivOK C.P.n v1 j d ∧
      Sparse.RefineSg.divScan C.P s.ptn s.hits g j d = R ∧
      PTree.get sparse.id.«j» le' = some (.Vint (ir (j : Int))) ∧ DivT le' d ∧
      MemOk C m' { s with lab := d.lab } ∧ Frame dsIds le le')
    (J := fun w le' m' => ∃ j g d, j < C.P.n ∧ C.P.n - j ≤ g + 1 ∧ w = C.P.n - j ∧ DivOK C.P.n v1 (j + 1) d ∧
      (if s.ptn j > C.P.level then Sparse.RefineSg.divScan C.P s.ptn s.hits g (j + 1) d else (d, j + 1)) = R ∧
      PTree.get sparse.id.«j» le' = some (.Vint (ir (j : Int))) ∧ DivT le' d ∧
      MemOk C m' { s with lab := d.lab } ∧ Frame dsIds le le')
    ?_ ?_ (n := C.P.n - j0) ⟨j0, C.P.n - j0, d0, hj0, Nat.le_refl _, rfl, hd0, hR, hjt, hT, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨j, g, d, hj, hg, rfl, hdo, hrun, hjt', hT', hM', hfr⟩
    have hF' := hF.frame hfr
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [divScan_succ] at hrun
    have hd1 := divStep_ok hn hI.hits hdo hj
    have hl := hdo.lab
    have q2 : d.v2 < C.P.n := by have := hdo.v23; have := hdo.v3j; omega
    have q3 : d.v3 < C.P.n := by have := hdo.v3j; omega
    have q1 : d.v1 < C.P.n := by have := hdo.v12; have := hdo.e1; omega
    have hlj := hl.1 j hj
    have hlj' : (((d.lab j).toNat : Nat) : Int) = d.lab j := Int.toNat_of_nonneg hlj.1
    adv
    apply wp_set_eval
    rw [eval_labI hF' hM' hD hj (eval_tv hjt') rfl]
    adv
    apply wp_set_eval
    rw [eval_hitsI (hF'.frame (le' := PTree.set sparse.id.«lj» (.Vint (ir (d.lab j))) le') (xs := [sparse.id.«lj»])
      (by frm)) hM' hD (c := (d.lab j).toNat) (by omega) (by rw [eval_tv (v := .Vint (ir (d.lab j))) (by tget), hlj']) rfl]
    adv
    -- the temporaries after `lj` and `w3`
    generalize hle1 : PTree.set sparse.id.«w3» (.Vint (ir (s.hits (d.lab j).toNat)))
      (PTree.set sparse.id.«lj» (.Vint (ir (d.lab j))) le') = le1
    have hF1 : Fix C le1 := by rw [← hle1]; exact hF'.frame (xs := [sparse.id.«w3», sparse.id.«lj»]) (by frm)
    have g1 : ∀ z, z ∉ [sparse.id.«w3», sparse.id.«lj»] → PTree.get z le1 = PTree.get z le' := by
      intro z hz; rw [← hle1]; repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
    have hT1 : DivT le1 d := ⟨by rw [g1 _ (by decide)]; exact hT'.v1, by rw [g1 _ (by decide)]; exact hT'.v2,
      by rw [g1 _ (by decide)]; exact hT'.v3, by rw [g1 _ (by decide)]; exact hT'.w1,
      by rw [g1 _ (by decide)]; exact hT'.w2⟩
    have hjt1 : PTree.get sparse.id.«j» le1 = some (.Vint (ir (j : Int))) := by rw [g1 _ (by decide)]; exact hjt'
    have hljt : PTree.get sparse.id.«lj» le1 = some (.Vint (ir (d.lab j))) := by rw [← hle1]; tget
    have hw3t : PTree.get sparse.id.«w3» le1 = some (.Vint (ir (s.hits (d.lab j).toNat))) := by rw [← hle1]; tget
    have hfr1 : Frame dsIds le le1 := fun z hz => by
      rw [g1 z (fun h => hz (by simp at h ⊢; rcases h with h | h <;> simp [h]))]; exact hfr z hz
    have hw3 := hI.hits (d.lab j).toNat
    have hw1 := hdo.w1
    have hw2 := hdo.w2
    -- each branch's end
    have fin : ∀ (d' : Sparse.RefineSg.Div) (le2 : temp_env) (m2 : mem), divStep s.hits j d = d' →
        DivT le2 d' → (∀ z, z ∉ [sparse.id.«v2», sparse.id.«v3», sparse.id.«w1», sparse.id.«w2»] →
          PTree.get z le2 = PTree.get z le1) →
        MemOk C m2 { s with lab := d'.lab } →
        ∃ jj gg dd, jj < C.P.n ∧ C.P.n - jj ≤ gg + 1 ∧ C.P.n - j = C.P.n - jj ∧ DivOK C.P.n v1 (jj + 1) dd ∧
          (if s.ptn jj > C.P.level then Sparse.RefineSg.divScan C.P s.ptn s.hits gg (jj + 1) dd else (dd, jj + 1)) = R ∧
          PTree.get sparse.id.«j» le2 = some (.Vint (ir (jj : Int))) ∧ DivT le2 dd ∧
          MemOk C m2 { s with lab := dd.lab } ∧ Frame dsIds le le2 := by
      intro d' le2 m2 hd' hT2 g2 hM2
      subst hd'
      refine ⟨j, g, _, hj, hg, rfl, hd1, hrun, by rw [g2 _ (by decide)]; exact hjt1, hT2, hM2, ?_⟩
      intro z hz
      rw [g2 z (fun h => hz (by simp at h ⊢; rcases h with h | h | h | h <;> simp [h]))]
      exact hfr1 z hz
    apply wp_if_eval
    rw [Exec.evalExpr, eval_tv hw3t, eval_tv hT1.w1]
    simp only [typeof, cop]
    rw [ir_eq hw3 hw1]
    by_cases e1 : s.hits (d.lab j).toNat = d.w1
    · simp only [e1, decide_true, ite_true]
      adv
      refine wp_labStore hF1 hM' hD hj (eval_tv hjt1) rfl (eval_labI hF1 hM' hD q3 (eval_tv hT1.v3) rfl) rfl ?_
      intro m2 hM2
      adv
      refine wp_labStore hF1 hM2 hD q3 (eval_tv hT1.v3) rfl (eval_labI hF1 hM2 hD q2 (eval_tv hT1.v2) rfl) rfl ?_
      intro m3 hM3
      adv
      refine wp_labStore hF1 hM3 hD q2 (eval_tv hT1.v2) rfl (eval_tv hljt) rfl ?_
      intro m4 hM4
      adv
      refine wp_inc hT1.v2 ?_
      adv
      refine wp_inc (by tget; exact hT1.v3) ?_
      refine ⟨by tr, by tr, ?_⟩
      refine fin _ _ m4 (by simp only [divStep, e1, ite_true]; rfl) ?_ ?_ hM4
      · exact ⟨by tget; exact hT1.v1, by tget; push_cast; rfl, by tget; push_cast; rfl, by tget; exact hT1.w1,
          by tget; exact hT1.w2⟩
      · intro z hz; repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
    · simp only [e1, decide_false, Bool.false_eq_true, ite_false]
      adv
      apply wp_if_eval
      rw [Exec.evalExpr, eval_tv hw3t, eval_tv hT1.w2]
      simp only [typeof, cop]
      rw [ir_eq hw3 hw2]
      by_cases e2 : s.hits (d.lab j).toNat = d.w2
      · simp only [e2, decide_true, ite_true]
        adv
        refine wp_labStore hF1 hM' hD hj (eval_tv hjt1) rfl (eval_labI hF1 hM' hD q3 (eval_tv hT1.v3) rfl) rfl ?_
        intro m2 hM2
        adv
        refine wp_labStore hF1 hM2 hD q3 (eval_tv hT1.v3) rfl (eval_tv hljt) rfl ?_
        intro m3 hM3
        adv
        refine wp_inc hT1.v3 ?_
        refine ⟨by tr, by tr, ?_⟩
        refine fin ⟨Sparse.RefineSg.upd (Sparse.RefineSg.upd d.lab j (d.lab d.v3)) d.v3 (d.lab j), d.v1, d.v2, d.v3 + 1, d.w1, d.w2⟩ _ m3
          (by unfold divStep; dsimp only; rw [if_neg e1, if_pos e2]) ?_ ?_ hM3
        · exact ⟨by tget; exact hT1.v1, by tget; exact hT1.v2, by tget; push_cast; rfl, by tget; exact hT1.w1,
            by tget; exact hT1.w2⟩
        · intro z hz; repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
      · simp only [e2, decide_false, Bool.false_eq_true, ite_false]
        adv
        apply wp_if_eval
        rw [Exec.evalExpr, eval_tv hw3t, eval_tv hT1.w1]
        simp only [typeof, cop]
        rw [ir_lt hw3 hw1]
        by_cases e3 : s.hits (d.lab j).toNat < d.w1
        · simp only [e3, decide_true, ite_true]
          adv
          refine wp_labStore hF1 hM' hD hj (eval_tv hjt1) rfl (eval_labI hF1 hM' hD q2 (eval_tv hT1.v2) rfl) rfl ?_
          intro m2 hM2
          adv
          refine wp_labStore hF1 hM2 hD q2 (eval_tv hT1.v2) rfl (eval_labI hF1 hM2 hD q1 (eval_tv hT1.v1) rfl) rfl ?_
          intro m3 hM3
          adv
          refine wp_labStore hF1 hM3 hD q1 (eval_tv hT1.v1) rfl (eval_tv hljt) rfl ?_
          intro m4 hM4
          adv
          apply wp_set_eval
          rw [eval_add1 hT1.v2]
          adv
          apply wp_set_eval
          rw [eval_add1 (by tget; exact hT1.v1)]
          adv
          refine wp_setv (by tget; exact hT1.w1) ?_
          adv
          refine wp_setv (by tget; exact hw3t) ?_
          refine ⟨by tr, by tr, ?_⟩
          refine fin ⟨Sparse.RefineSg.upd (Sparse.RefineSg.upd (Sparse.RefineSg.upd d.lab j (d.lab d.v2)) d.v2 (Sparse.RefineSg.upd d.lab j (d.lab d.v2) d.v1)) d.v1 (d.lab j),
            d.v1, d.v1 + 1, d.v2 + 1, s.hits (d.lab j).toNat, d.w1⟩ _ m4
            (by unfold divStep; dsimp only; rw [if_neg e1, if_neg e2, if_pos e3]) ?_ ?_ hM4
          · exact ⟨by tget; exact hT1.v1, by tget, by tget, by tget, by tget⟩
          · intro z hz; repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
        · simp only [e3, decide_false, Bool.false_eq_true, ite_false]
          adv
          apply wp_if_eval
          rw [Exec.evalExpr, eval_tv hw3t, eval_tv hT1.w2]
          simp only [typeof, cop]
          rw [ir_lt hw3 hw2]
          by_cases e4 : s.hits (d.lab j).toNat < d.w2
          · simp only [e4, decide_true, ite_true]
            adv
            refine wp_labStore hF1 hM' hD hj (eval_tv hjt1) rfl (eval_labI hF1 hM' hD q2 (eval_tv hT1.v2) rfl) rfl ?_
            intro m2 hM2
            adv
            refine wp_labStore hF1 hM2 hD q2 (eval_tv hT1.v2) rfl (eval_tv hljt) rfl ?_
            intro m3 hM3
            adv
            apply wp_set_eval
            rw [eval_add1 hT1.v2]
            adv
            refine wp_setv (by tget; exact hw3t) ?_
            refine ⟨by tr, by tr, ?_⟩
            refine fin ⟨Sparse.RefineSg.upd (Sparse.RefineSg.upd d.lab j (d.lab d.v2)) d.v2 (d.lab j), d.v1, d.v2, d.v2 + 1, d.w1,
              s.hits (d.lab j).toNat⟩ _ m3
              (by unfold divStep; dsimp only; rw [if_neg e1, if_neg e2, if_neg e3, if_pos e4]) ?_ ?_ hM3
            · exact ⟨by tget; exact hT1.v1, by tget; exact hT1.v2, by tget, by tget; exact hT1.w1, by tget⟩
            · intro z hz; repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
          · simp only [e4, decide_false, Bool.false_eq_true, ite_false]
            apply wp_skip
            refine ⟨by tr, by tr, ?_⟩
            refine fin d _ m' (by unfold divStep; dsimp only; rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4])
              hT1 (fun z _ => rfl) hM'
  · rintro w le' m' ⟨j, g, d, hj, hg, rfl, hdo, hrun, hjt', hT', hM', hfr⟩
    have hF' := hF.frame hfr
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hjt']
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
    apply wp_if_eval
    rw [Exec.evalExpr, eval_ptnI (hF'.frame (xs := [sparse.id.«j», idOf 729]) (by frm)) hM' hD hj
      (eval_tv (by tget)) rfl, eval_tv (by tget; exact hF'.level)]
    simp only [typeof, cop]
    rw [ir_lt hD.lev (hI.ptn j)]
    have hfr2 : Frame dsIds le
        (PTree.set sparse.id.«j» (.Vint (ir ((j : Int) + 1))) (PTree.set (idOf 729) (.Vint (ir j)) le')) :=
      Frame.set' (Frame.set' hfr (by simp) _) (by simp) _
    have hT2 : DivT (PTree.set sparse.id.«j» (.Vint (ir ((j : Int) + 1))) (PTree.set (idOf 729) (.Vint (ir j)) le')) d :=
      ⟨by tget; exact hT'.v1, by tget; exact hT'.v2, by tget; exact hT'.v3, by tget; exact hT'.w1,
        by tget; exact hT'.w2⟩
    by_cases hgt : C.P.level < s.ptn j
    · rw [ite_eq_left (by simpa using hgt)]
      simp only [gt_iff_lt, hgt, ite_true] at hrun
      have hj3 : j + 1 < C.P.n := by
        have := hI.last
        rcases Nat.lt_or_ge (j + 1) C.P.n with h | h
        · exact h
        · have : j = C.P.n - 1 := by omega
          subst this; omega
      apply wp_skip
      refine ⟨by tr, by tr, C.P.n - (j + 1), by omega, j + 1, g, d, hj3, by omega, rfl, hdo, hrun, ?_, hT2, hM', hfr2⟩
      rw [temps_gss]; push_cast; rfl
    · rw [ite_eq_right (by simpa using hgt)]
      simp only [gt_iff_lt, hgt, ite_false] at hrun
      apply wp_break
      subst hrun
      refine ⟨by tr, by tr, hQ _ _ hfr2 hT2 ?_ hM'⟩
      rw [temps_gss]; push_cast; rfl

end NautyVerified.Proofs.RefineSg
