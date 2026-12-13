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

/-- One step of `wp_seq`. -/
macro "seq1" : tactic => `(tactic| (apply wp_seq; simp only [seqPost, Post.after]))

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

/-- `cst[lab[k]] = v`, `lab[k]` a vertex. -/
theorem wp_cstLab {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hl : ∀ i < C.P.n, 0 ≤ s.lab i ∧ s.lab i < C.P.n)
    {a rhs : expr} {c : Nat} (hc : c < C.P.n) {x : Int}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hr : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', MemOk C m' { s with cst := Sparse.RefineSg.upd s.cst (s.lab c).toNat x } → Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» a)) rhs) Q empty_env le m := by
  have hlc := hl c hc
  refine wp_cstStoreA hF hM hD (c := (s.lab c).toNat) (by omega) ?_ rfl hr hrty hQ
  rw [eval_labI hF hM hD hc ha hty, Int.toNat_of_nonneg hlc.1]

/-- `for (; k < v3; ++k) cst[lab[k]] = v2;`, from `k = v2`. -/
theorem wp_cstLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hl : ∀ i < C.P.n, 0 ≤ s.lab i ∧ s.lab i < C.P.n)
    {v2 v3 : Nat} (h23 : v2 ≤ v3) (h3 : v3 ≤ C.P.n)
    (hkt : PTree.get sparse.id.«k» le = some (.Vint (ir (v2 : Int))))
    (hv2t : PTree.get sparse.id.«v2» le = some (.Vint (ir (v2 : Int))))
    (hv3t : PTree.get sparse.id.«v3» le = some (.Vint (ir (v3 : Int))))
    (hQ : ∀ le' m', Frame [sparse.id.«k»] le le' →
      MemOk C m' { s with cst := Sparse.RefineSg.setRun s.lab v2 v3 (v3 - v2) v2 s.cst } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f cstLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.setRun s.lab v2 v3 (v3 - v2) v2 s.cst = R at hQ
  refine wp_loopE
    (I := fun w le' m' => ∃ k g c, v2 ≤ k ∧ k ≤ v3 ∧ v3 - k ≤ g ∧ w = v3 - k ∧
      Sparse.RefineSg.setRun s.lab v2 v3 g k c = R ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir (k : Int))) ∧ MemOk C m' { s with cst := c } ∧
      Frame [sparse.id.«k»] le le')
    (J := fun w le' m' => ∃ k g c, v2 ≤ k ∧ k < v3 ∧ v3 - k ≤ g + 1 ∧ w = v3 - k ∧
      Sparse.RefineSg.setRun s.lab v2 v3 g (k + 1) c = R ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir (k : Int))) ∧ MemOk C m' { s with cst := c } ∧
      Frame [sparse.id.«k»] le le')
    ?_ ?_ (n := v3 - v2) ⟨v2, v3 - v2, s.cst, Nat.le_refl _, h23, Nat.le_refl _, rfl, hR, hkt, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨k, g, c, h1, h2, hg, rfl, hrun, hkt', hM', hfr⟩
    have hF' := hF.frame hfr
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hkt', typeof, cop]
    rw [show PTree.get sparse.id.«v3» le' = some (.Vint (ir (v3 : Int))) by rw [hfr _ (by decide)]; exact hv3t]
    simp only [typeof, cop]
    rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hk : k < v3
    · simp only [show (k : Int) < v3 by omega, decide_true, ite_true]
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.setRun, if_pos hk] at hrun
      apply wp_skip
      adv
      refine wp_cstLab (s := { s with cst := c }) hF' hM' hD hl (c := k) (by omega) (eval_tv hkt') rfl
        (eval_tv (by rw [hfr _ (by decide)]; exact hv2t)) rfl ?_
      intro m2 hM2
      exact ⟨by tr, by tr, k, g, _, h1, hk, by omega, rfl, hrun, hkt', hM2, hfr⟩
    · simp only [show ¬ (k : Int) < v3 by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      have : k = v3 := by omega
      subst this
      have e : Sparse.RefineSg.setRun s.lab v2 k g k c = c := by
        cases g <;> simp [Sparse.RefineSg.setRun]
      rw [e] at hrun
      subst hrun
      exact ⟨by tr, by tr, hQ _ _ hfr hM'⟩
  · rintro w le' m' ⟨k, g, c, h1, h2, hg, rfl, hrun, hkt', hM', hfr⟩
    refine wp_incr hkt' ⟨by tr, by tr, v3 - (k + 1), by omega, k + 1, g, c, by omega, by omega, by omega, rfl, hrun,
      ?_, hM', Frame.set' hfr (by simp) _⟩
    rw [temps_gss]; push_cast; rfl

/-- `for (; k < j-1 && hits[lab[k+1]] == w3; ++k) cst[lab[k+1]] = l;` -/
theorem wp_fragRun {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s)
    {j l k0 : Nat} {w3 : Int} (hj : 1 ≤ j) (hjn : j ≤ C.P.n) (hw3 : InInt w3) (hl : l < 2147483648)
    (hk0 : k0 < 2147483647)
    (hkt : PTree.get sparse.id.«k» le = some (.Vint (ir (k0 : Int))))
    (hjt : PTree.get sparse.id.«j» le = some (.Vint (ir (j : Int))))
    (hw3t : PTree.get sparse.id.«w3» le = some (.Vint (ir w3)))
    (hlt : PTree.get sparse.id.«l» le = some (.Vint (ir (l : Int))))
    (hQ : ∀ le' m', Frame [sparse.id.«k», idOf 745] le le' →
      PTree.get sparse.id.«k» le' =
        some (.Vint (ir ((Sparse.RefineSg.fragRun s.lab s.hits (j - 1) l w3 (j - 1 - k0) k0 s.cst).1 : Int))) →
      MemOk C m' { s with cst := (Sparse.RefineSg.fragRun s.lab s.hits (j - 1) l w3 (j - 1 - k0) k0 s.cst).2 } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f fragRunLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.fragRun s.lab s.hits (j - 1) l w3 (j - 1 - k0) k0 s.cst = R at hQ
  have hjm := eval_sub1 (e := empty_env) (m := m) (by omega) hjt
  refine wp_loopE
    (I := fun w le' m' => ∃ k g c, j - 1 - k ≤ g ∧ w = j - 1 - k ∧
      Sparse.RefineSg.fragRun s.lab s.hits (j - 1) l w3 g k c = R ∧ k < 2147483647 ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir (k : Int))) ∧ MemOk C m' { s with cst := c } ∧
      Frame [sparse.id.«k», idOf 745] le le')
    (J := fun w le' m' => ∃ k g c, k < j - 1 ∧ j - 1 - k ≤ g + 1 ∧ w = j - 1 - k ∧
      Sparse.RefineSg.fragRun s.lab s.hits (j - 1) l w3 g (k + 1) c = R ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir (k : Int))) ∧ MemOk C m' { s with cst := c } ∧
      Frame [sparse.id.«k», idOf 745] le le')
    ?_ ?_ (n := j - 1 - k0) ⟨k0, j - 1 - k0, s.cst, Nat.le_refl _, rfl, hR, hk0, hkt, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨k, g, c, hg, rfl, hrun, hk31, hkt', hM', hfr⟩
    have hF' := hF.frame hfr
    have g0 : ∀ z, z ∉ [sparse.id.«k», idOf 745] → PTree.get z le' = PTree.get z le := fun z hz => hfr z hz
    adv
    apply wp_if_eval
    rw [Exec.evalExpr, eval_tv hkt', eval_sub1 (by omega) (by rw [g0 _ (by decide)]; exact hjt)]
    simp only [typeof, cop]
    rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hfr1 : ∀ v, Frame [sparse.id.«k», idOf 745] le (PTree.set (idOf 745) v le') :=
      fun v => Frame.set' hfr (by simp) _
    by_cases hk : k < j - 1
    · simp only [show (k : Int) < ((j - 1 : Nat) : Int) by omega, decide_true, ite_true]
      adv
      apply wp_set_eval
      have hk1 : k + 1 < C.P.n := by omega
      rw [Exec.evalExpr, Exec.evalExpr, eval_hitsLab hF' hM' hD hk1 (hI.lab _ hk1) (eval_add1 hkt') rfl,
        eval_tv (by rw [g0 _ (by decide)]; exact hw3t)]
      simp only [typeof, cop]
      rw [ir_eq (hI.hits _) hw3, cast_bool]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool]
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      by_cases he : s.hits (s.lab (k + 1)).toNat = w3
      · simp only [he, decide_true, ite_true]
        simp only [Sparse.RefineSg.fragRun, if_pos (And.intro hk he)] at hrun
        apply wp_skip
        adv
        refine wp_cstLab (s := { s with cst := c }) (hF'.frame (xs := [idOf 745]) (by frm)) hM' hD hI.lab hk1
          (eval_add1 (by tget; exact hkt')) rfl (eval_tv (by tget; rw [g0 _ (by decide)]; exact hlt)) rfl ?_
        intro m2 hM2
        exact ⟨by tr, by tr, k, g, _, hk, by omega, rfl, hrun, by tget; exact hkt', hM2, hfr1 _⟩
      · simp only [he, decide_false, Bool.false_eq_true, ite_false]
        simp only [Sparse.RefineSg.fragRun, if_neg (fun h : k < j - 1 ∧ _ => he h.2)] at hrun
        apply wp_break
        subst hrun
        exact ⟨by tr, by tr, hQ _ _ (hfr1 _) (by tget; exact hkt') hM'⟩
    · simp only [show ¬ (k : Int) < ((j - 1 : Nat) : Int) by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_set_eval
      simp only [Exec.evalExpr]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
      have e : Sparse.RefineSg.fragRun s.lab s.hits (j - 1) l w3 g k c = (k, c) := by
        cases g <;> simp [Sparse.RefineSg.fragRun, hk]
      rw [e] at hrun
      subst hrun
      apply wp_break
      exact ⟨by tr, by tr, hQ _ _ (hfr1 _) (by tget; exact hkt') hM'⟩
  · rintro w le' m' ⟨k, g, c, hk, hg, rfl, hrun, hkt', hM', hfr⟩
    refine wp_incr hkt' ⟨by tr, by tr, j - 1 - (k + 1), by omega, k + 1, g, c, by omega, rfl, hrun, by omega,
      ?_, hM', Frame.set' hfr (by simp) _⟩
    rw [temps_gss]; push_cast; rfl

/-- `NV_SGADD(x)`. -/
theorem wp_addA {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {y : ident} {x : Nat} (hx : x < C.P.n)
    (hy : PTree.get y le = some (.Vint (ir x)))
    (hQ : ∀ m', MemOk C m' { s with active := Sparse.RefineSg.addElt s.active x } → Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (aword (tv y)) (.Ebinop .Oor (aword (tv y)) (nvBit (tv y)) tulong)) Q empty_env le m := by
  have hm : C.P.m < 2147483648 := by have := hD.m_lt; omega
  have hc64 : x / 64 < C.P.m := by have := hD.n_le; omega
  have hc' : x < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have ha : Exec.evalExpr sge empty_env le m (tv y) = some (.Vint (ir x)) := by
    simp only [Exec.evalExpr, hy]
  exact wp_storeA hM.as hm hF.as hc64 hc' ha rfl (eval_orA hM.as hm hF.as hc64 hc' ha rfl) rfl
    fun m1 hst1 harr1 => hQ m1 (hM.setAs hc64 hst1 harr1)

/-- `t = nactive; nactive = t + 1; act[t] = y;` -/
theorem wp_actPush {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {y t : ident} {x : Nat}
    (hy : PTree.get y le = some (.Vint (ir x))) (hyn : y ≠ sparse.id.«nactive») (hyt : y ≠ t)
    (ht : t ≠ sparse.id.«nactive») (hta : sparse.id.«act» ≠ t) (hna : s.nactive < C.P.n)
    (hnt : PTree.get sparse.id.«nactive» le = some (.Vint (ir s.nactive)))
    (hQ : ∀ m', MemOk C m' { s with act := Sparse.RefineSg.upd s.act s.nactive x, nactive := s.nactive + 1 } →
      Q.normal E0 empty_env (PTree.set sparse.id.«nactive» (.Vint (ir ((s.nactive : Int) + 1)))
        (PTree.set t (.Vint (ir s.nactive)) le)) m') :
    Wp xi sge f (.Ssequence (.Ssequence (sk (.Sset t (tv sparse.id.«nactive»)))
      (.Sset sparse.id.«nactive» (.Ebinop .Oadd (tv t) (ci 1 tint) tint)))
      (.Sassign (ix sparse.id.«act» (tv t)) (tv y))) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  adv
  apply wp_set_eval
  simp only [Exec.evalExpr, hnt]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
  have hact : PTree.get sparse.id.«act» (PTree.set sparse.id.«nactive» (.Vint (ir ((s.nactive : Int) + 1)))
      (PTree.set t (.Vint (ir s.nactive)) le)) = some (.Vptr C.bact C.oact) := by
    rw [temps_gso (h := by decide), temps_gso (h := hta)]
    exact hF.aq
  have hyv : PTree.get y (PTree.set sparse.id.«nactive» (.Vint (ir ((s.nactive : Int) + 1)))
      (PTree.set t (.Vint (ir s.nactive)) le)) = some (.Vint (ir x)) := by
    rw [temps_gso (h := hyn), temps_gso (h := hyt)]
    exact hy
  refine wp_storeI hM.aq hn hact (c := s.nactive) hna
    (by simp only [Exec.evalExpr]; rw [temps_gso (h := ht), temps_gss]) rfl (x := x)
    (by simp only [Exec.evalExpr]; exact hyv) rfl ?_
  intro m2 hst2 harr2
  exact hQ m2 ((hM.setAq hna hst2 harr2).scal (s.nactive + 1) _ _ _ _)

abbrev frIds : List ident :=
  [sparse.id.«k», sparse.id.«numcells», sparse.id.«l», sparse.id.«nactive», idOf 744, sparse.id.«w3»,
   sparse.id.«longcode», idOf 745, sparse.id.«size», sparse.id.«bigsize», sparse.id.«bigpos»]

/-- The extra fragments `v3..j-1`. -/
theorem wp_frags {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) (hT : StT le s)
    {j k0 g0 : Nat} {bs0 bp0 : Int} (hj1 : 1 ≤ j) (hjn : j ≤ C.P.n) (hk0 : k0 ≤ j - 1) (hg0 : j - 1 - k0 ≤ g0)
    (hbs : InInt bs0) (hbp : -1 ≤ bp0 ∧ bp0 < s.nactive)
    (hkt : PTree.get sparse.id.«k» le = some (.Vint (ir (k0 : Int))))
    (hjt : PTree.get sparse.id.«j» le = some (.Vint (ir (j : Int))))
    (hbst : PTree.get sparse.id.«bigsize» le = some (.Vint (ir bs0)))
    (hbpt : PTree.get sparse.id.«bigpos» le = some (.Vint (ir bp0)))
    {r : St × Nat × Int × Int} (hr : Sparse.RefineSg.frags C.P (j - 1) g0 (s, k0, bs0, bp0) = some r)
    (hQ : ∀ le' m', Frame frIds le le' → StT le' r.1 →
      PTree.get sparse.id.«bigpos» le' = some (.Vint (ir r.2.2.2)) → -1 ≤ r.2.2.2 → r.2.2.2 < r.1.nactive →
      MemOk C m' r.1 → Inv C.P r.1 → Q.normal E0 empty_env le' m') :
    Wp xi sge f fragsLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  refine wp_loopE
    (I := fun w le' m' => ∃ (s1 : St) (k g : Nat) (bs bp : Int), Inv C.P s1 ∧ MemOk C m' s1 ∧ StT le' s1 ∧
      k ≤ j - 1 ∧ j - 1 - k ≤ g ∧ w = j - 1 - k ∧
      Sparse.RefineSg.frags C.P (j - 1) g (s1, k, bs, bp) = some r ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir (k : Int))) ∧
      PTree.get sparse.id.«bigsize» le' = some (.Vint (ir bs)) ∧
      PTree.get sparse.id.«bigpos» le' = some (.Vint (ir bp)) ∧ InInt bs ∧ -1 ≤ bp ∧ bp < s1.nactive ∧
      Frame frIds le le')
    (J := fun w le' m' => ∃ (s1 : St) (k g : Nat) (bs bp : Int), Inv C.P s1 ∧ MemOk C m' s1 ∧ StT le' s1 ∧
      k ≤ j - 1 ∧ j - 1 - k ≤ g ∧ j - 1 - k < w ∧
      Sparse.RefineSg.frags C.P (j - 1) g (s1, k, bs, bp) = some r ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir (k : Int))) ∧
      PTree.get sparse.id.«bigsize» le' = some (.Vint (ir bs)) ∧
      PTree.get sparse.id.«bigpos» le' = some (.Vint (ir bp)) ∧ InInt bs ∧ -1 ≤ bp ∧ bp < s1.nactive ∧
      Frame frIds le le')
    ?_ ?_ (n := j - 1 - k0) ⟨s, k0, g0, bs0, bp0, hI, hM, hT, hk0, hg0, rfl, hr, hkt, hbst, hbpt, hbs, hbp.1, hbp.2,
      Frame.refl _ _⟩
  · rintro w le' m' ⟨s1, k, g, bs, bp, hI1, hM1, hT1, hkj, hg, rfl, hrun, hkt', hbst', hbpt', hbs', hbp1, hbp2, hfr⟩
    have hF' := hF.frame hfr
    have g0 : ∀ z, z ∉ frIds → PTree.get z le' = PTree.get z le := fun z hz => hfr z hz
    have hjt' : PTree.get sparse.id.«j» le' = some (.Vint (ir (j : Int))) := by rw [g0 _ (by decide)]; exact hjt
    adv
    apply wp_if_eval
    rw [Exec.evalExpr, eval_tv hkt', eval_sub1 hj1 hjt']
    simp only [typeof, cop]
    rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hk : k < j - 1
    · simp only [show (k : Int) < ((j - 1 : Nat) : Int) by omega, decide_true, ite_true]
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.frags, if_pos hk] at hrun
      split at hrun
      · cases hrun
      rename_i s2 hs2
      have hkn : k < C.P.n := by omega
      have hk1 : k + 1 < C.P.n := by omega
      -- the enqueue
      have hs2' := hs2
      unfold Sparse.RefineSg.enqueue at hs2'
      split at hs2'
      rotate_left; · cases hs2'
      rename_i hna
      simp only [Option.some.injEq] at hs2'
      subst hs2'
      apply wp_skip
      adv
      refine wp_ptnStore hF' hM1 hD hkn (eval_tv hkt') rfl (eval_tv hF'.level) rfl ?_
      intro m2 hM2
      adv
      refine wp_inc hT1.numcells ?_
      adv
      apply wp_set_eval
      rw [eval_add1 (by tget; exact hkt')]
      adv
      generalize hle2 : PTree.set sparse.id.«l» (.Vint (ir ((k + 1 : Nat) : Int)))
        (PTree.set sparse.id.«numcells» (.Vint (ir (s1.numcells + 1))) le') = le2
      have g2 : ∀ z, z ∉ [sparse.id.«l», sparse.id.«numcells»] → PTree.get z le2 = PTree.get z le' := by
        intro z hz; rw [← hle2]; repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
      have hF2 : Fix C le2 := by rw [← hle2]; exact hF'.frame (xs := [sparse.id.«l», sparse.id.«numcells»]) (by frm)
      have hlt2 : PTree.get sparse.id.«l» le2 = some (.Vint (ir ((k + 1 : Nat) : Int))) := by rw [← hle2]; tget
      refine wp_addA hF2 hM2 hD hk1 hlt2 ?_
      intro m3 hM3
      seq1
      refine wp_actPush hF2 hM3 hD (t := idOf 744) hlt2 (by decide) (by decide) (by decide) (by decide) hna
        (by rw [g2 _ (by decide)]; exact hT1.nactive) ?_
      intro m4 hM4
      generalize hS2 : ({ s1 with ptn := Sparse.RefineSg.upd s1.ptn k C.P.level, numcells := Sparse.RefineSg.i32 (s1.numcells + 1), active := Sparse.RefineSg.addElt s1.active (k + 1), act := Sparse.RefineSg.upd s1.act s1.nactive ((k + 1 : Nat) : Int), nactive := s1.nactive + 1 } : St) = s2 at hrun
      have hM4' : MemOk C m4 s2 := by
        rw [← hS2]; exact hM4.scal (s1.nactive + 1) s1.longcode (Sparse.RefineSg.i32 (s1.numcells + 1)) s1.mv1 s1.mv2
      have hI2 : Inv C.P s2 := by
        rw [← hS2]
        exact (((hI1.wPtn hD k).wNc (s1.numcells + 1)).enq hn (x := k + 1) hk1 hs2).1
      have hna2 : s2.nactive = s1.nactive + 1 := by rw [← hS2]
      generalize hle3 : PTree.set sparse.id.«nactive» (.Vint (ir ((s1.nactive : Int) + 1)))
        (PTree.set (idOf 744) (.Vint (ir s1.nactive)) le2) = le3
      have hfr3 : Frame frIds le le3 := by
        rw [← hle3, ← hle2]
        exact Frame.set' (Frame.set' (Frame.set' (Frame.set' hfr (by simp) _) (by simp) _) (by simp) _) (by simp) _
      have hF3 : Fix C le3 := hF.frame hfr3
      have hT3 : StT le3 s2 := by
        rw [← hS2, ← hle3, ← hle2]
        exact ⟨by tget; simp, by tget; rw [ir_i32], by tget; exact hT1.mv1, by tget; exact hT1.mv2,
          by tget; exact hT1.longcode⟩
      have hl3 : PTree.get sparse.id.«l» le3 = some (.Vint (ir ((k + 1 : Nat) : Int))) := by
        rw [← hle3]; tget; exact hlt2
      have hj3 : PTree.get sparse.id.«j» le3 = some (.Vint (ir (j : Int))) := by
        rw [hfr3 _ (by decide)]; exact hjt
      have hbs3 : PTree.get sparse.id.«bigsize» le3 = some (.Vint (ir bs)) := by
        rw [← hle3, ← hle2]; tget; exact hbst'
      have hbp3 : PTree.get sparse.id.«bigpos» le3 = some (.Vint (ir bp)) := by
        rw [← hle3, ← hle2]; tget; exact hbpt'
      -- `w3 = hits[lab[l]]; mash(w3)`
      have hw3I := hI2.hits (s2.lab (k + 1)).toNat
      adv
      apply wp_set_eval
      rw [eval_hitsLab hF3 hM4' hD hk1 (hI2.lab _ hk1) (eval_tv hl3) rfl]
      adv
      refine wp_mashI (by tget; exact hT3.longcode) hI2.code
        (eval_tv (v := .Vint (ir (s2.hits (s2.lab (k + 1)).toNat))) (by tget)) rfl hw3I ?_
      generalize hle4 : PTree.set sparse.id.«longcode»
        (.Vlong (lr (Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat) : Nat)))
        (PTree.set sparse.id.«w3» (.Vint (ir (s2.hits (s2.lab (k + 1)).toNat))) le3) = le4
      have hfr4 : Frame frIds le le4 := by
        rw [← hle4]; exact Frame.set' (Frame.set' hfr3 (by simp) _) (by simp) _
      have hF4 : Fix C le4 := hF.frame hfr4
      have hl4 : PTree.get sparse.id.«l» le4 = some (.Vint (ir ((k + 1 : Nat) : Int))) := by
        rw [← hle4]; tget; exact hl3
      -- the run `l..k`
      try dsimp only at hrun
      have hc := fragRun_ok hn s2.lab s2.hits (jm1 := j - 1) (l := k + 1) (w3 := s2.hits (s2.lab (k + 1)).toNat)
        (by omega) (j - 1 - (k + 1)) (k + 1) s2.cst ⟨hI2.cst, hI2.cstI⟩
      generalize hfrR : Sparse.RefineSg.fragRun s2.lab s2.hits (j - 1) (k + 1) (s2.hits (s2.lab (k + 1)).toNat)
        (j - 1 - (k + 1)) (k + 1) s2.cst = fr at hrun hc
      adv
      apply wp_set_eval
      rw [eval_tv hl4]
      refine wp_fragRun (s := { s2 with longcode := Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat) })
        (hF4.frame (xs := [sparse.id.«k»]) (by frm))
        (hM4'.scal s2.nactive (Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat)) s2.numcells s2.mv1 s2.mv2)
        hD (hI2.wMash _) (j := j) (l := k + 1) (k0 := k + 1) (w3 := s2.hits (s2.lab (k + 1)).toNat) hj1 hjn hw3I
        (by omega) (by omega) (by tget) (by tget; rw [← hle4]; tget; exact hj3)
        (by tget; rw [← hle4]; tget) (by tget; exact hl4) ?_
      intro le5 m5 hfr5 hk5 hM5
      dsimp only at hk5 hM5
      rw [hfrR] at hk5 hM5
      obtain ⟨k2, c2⟩ := fr
      dsimp only at hrun hc hk5 hM5
      have hk2 : k + 1 ≤ k2 ∧ k2 ≤ j - 1 := ⟨hc.2.1, hc.2.2 (by omega)⟩
      have hfr5' : Frame frIds le le5 :=
        Frame.trans (Frame.set' hfr4 (by simp) _) (hfr5.mono (by decide))
      have hF5 : Fix C le5 := hF.frame hfr5'
      have hl5 : PTree.get sparse.id.«l» le5 = some (.Vint (ir ((k + 1 : Nat) : Int))) := by
        rw [hfr5 _ (by decide)]; tget; exact hl4
      have hT5 : StT le5 { s2 with longcode := Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat) } := by
        have : StT le4 { s2 with longcode := Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat) } := by
          rw [← hle4]
          exact ⟨by tget; exact hT3.nactive, by tget; exact hT3.numcells, by tget; exact hT3.mv1,
            by tget; exact hT3.mv2, by tget⟩
        exact (this.frame (xs := [sparse.id.«k»]) (by frm)).frame hfr5
      have hbs5 : PTree.get sparse.id.«bigsize» le5 = some (.Vint (ir bs)) := by
        rw [hfr5 _ (by decide)]; tget; rw [← hle4]; tget; exact hbs3
      have hbp5 : PTree.get sparse.id.«bigpos» le5 = some (.Vint (ir bp)) := by
        rw [hfr5 _ (by decide)]; tget; rw [← hle4]; tget; exact hbp3
      have hna5 : PTree.get sparse.id.«nactive» le5 = some (.Vint (ir (s2.nactive : Int))) := hT5.nactive
      -- the end of the iteration
      have fin : ∀ (c : Nat → Int) (bs' bp' : Int) (le6 : temp_env) (m6 : mem),
          Sparse.RefineSg.frags C.P (j - 1) g
            ({ s2 with longcode := Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat), cst := c },
              k2, bs', bp') = some r →
          CstOK C.P.n c →
          MemOk C m6 { s2 with longcode := Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat), cst := c } →
          Frame [sparse.id.«size», sparse.id.«bigsize», sparse.id.«bigpos»] le5 le6 →
          PTree.get sparse.id.«bigsize» le6 = some (.Vint (ir bs')) →
          PTree.get sparse.id.«bigpos» le6 = some (.Vint (ir bp')) →
          InInt bs' → -1 ≤ bp' → bp' < s2.nactive →
          ∃ (s1 : St) (k' g' : Nat) (bs bp : Int), Inv C.P s1 ∧ MemOk C m6 s1 ∧ StT le6 s1 ∧
            k' ≤ j - 1 ∧ j - 1 - k' ≤ g' ∧ j - 1 - k' < j - 1 - k ∧
            Sparse.RefineSg.frags C.P (j - 1) g' (s1, k', bs, bp) = some r ∧
            PTree.get sparse.id.«k» le6 = some (.Vint (ir (k' : Int))) ∧
            PTree.get sparse.id.«bigsize» le6 = some (.Vint (ir bs)) ∧
            PTree.get sparse.id.«bigpos» le6 = some (.Vint (ir bp)) ∧ InInt bs ∧ -1 ≤ bp ∧ bp < s1.nactive ∧
            Frame frIds le le6 := by
        intro c bs' bp' le6 m6 hrun' hcc hM6 hf6 hbs6 hbp6 hb1 hb2 hb3
        refine ⟨_, k2, g, bs', bp', ((hI2.wMash _).wCst hcc), hM6,
          (let h := hT5.frame hf6; ⟨h.1, h.2, h.3, h.4, h.5⟩), by omega, by omega, by omega,
          hrun', by rw [hf6 _ (by decide)]; exact hk5, hbs6, hbp6, hb1, hb2, hb3,
          hfr5'.trans (hf6.mono (by decide))⟩
      -- `size = k - l + 1`
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr, hk5, hl5, typeof, cop, ir_sub, ir_add]
      generalize hsz : (k2 : Int) - ((k + 1 : Nat) : Int) + 1 = sz at hrun ⊢
      have hszI : InInt sz := ⟨by omega, by omega⟩
      have hsz1 : 1 ≤ sz := by omega
      have hcl : ∀ x : Int, 0 ≤ x → x ≤ C.P.n →
          CstOK C.P.n (Sparse.RefineSg.upd c2 (s2.lab (k + 1)).toNat x) :=
        fun x h0 h1 => hc.1.upd hn _ h0 h1
      have hF6 := hF5.frame (xs := [sparse.id.«size»]) (le' := PTree.set sparse.id.«size» (.Vint (ir sz)) le5) (by frm)
      have hl6 : PTree.get sparse.id.«l» (PTree.set sparse.id.«size» (.Vint (ir sz)) le5) =
          some (.Vint (ir ((k + 1 : Nat) : Int))) := by tget; exact hl5
      have hbs6 : PTree.get sparse.id.«bigsize» (PTree.set sparse.id.«size» (.Vint (ir sz)) le5) =
          some (.Vint (ir bs)) := by tget; exact hbs5
      adv
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, cop]
      rw [ir_eq hszI (by decide)]
      try simp only [bool_val_of_bool]
      by_cases h1 : sz = 1
      · subst h1
        simp only [decide_true, ite_true]
        rw [if_pos rfl, if_neg (fun h => h.1 rfl)] at hrun
        try dsimp only at hrun
        adv
        refine wp_cstLab (s := { s2 with longcode := Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat), cst := c2 }) hF6 hM5 hD hI2.lab hk1 (eval_tv hl6) rfl (eval_tv hF6.n) rfl ?_
        intro m6 hM6
        exact ⟨by tr, by tr, fin _ bs bp _ m6 hrun (hcl _ (by omega) (by omega)) hM6 (by frm)
          (by tget; exact hbs5) (by tget; exact hbp5) hbs' hbp1 (by omega)⟩
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
        rw [if_neg h1] at hrun
        adv
        refine wp_cstLab (s := { s2 with longcode := Sparse.RefineSg.mash s2.longcode (s2.hits (s2.lab (k + 1)).toNat), cst := c2 }) hF6 hM5 hD hI2.lab hk1 (eval_tv hl6) rfl (eval_tv hl6) rfl ?_
        intro m6 hM6
        adv
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, hbs6, typeof, cop]
        rw [ir_lt hbs' hszI]
        try simp only [bool_val_of_bool]
        by_cases h2 : bs < sz
        · simp only [h2, decide_true, ite_true]
          rw [if_pos ⟨h1, h2⟩] at hrun
          dsimp only at hrun
          adv
          apply wp_set_eval
          simp only [Exec.evalExpr, temps_gss]
          adv
          apply wp_set_eval
          rw [eval_sub1 (c := s2.nactive) (by omega) (by tget; exact hna5)]
          refine ⟨by tr, by tr, ?_⟩
          have e1 : ((s2.nactive - 1 : Nat) : Int) = (s2.nactive : Int) - 1 := by omega
          refine fin _ sz ((s2.nactive - 1 : Nat) : Int) _ m6 (by rw [e1]; exact hrun) (hcl _ (by omega) (by omega))
            hM6 (by frm) (by tget) (by tget) hszI (by omega) (by omega)
        · simp only [h2, decide_false, Bool.false_eq_true, ite_false]
          rw [if_neg (fun h => h2 h.2)] at hrun
          dsimp only at hrun
          apply wp_skip
          exact ⟨by tr, by tr, fin _ bs bp _ m6 hrun (hcl _ (by omega) (by omega)) hM6 (by frm)
            (by tget; exact hbs5) (by tget; exact hbp5) hbs' hbp1 (by omega)⟩
    · simp only [show ¬ (k : Int) < ((j - 1 : Nat) : Int) by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      have e : Sparse.RefineSg.frags C.P (j - 1) g (s1, k, bs, bp) = some (s1, k, bs, bp) := by
        cases g <;> simp [Sparse.RefineSg.frags, hk]
      rw [e, Option.some.injEq] at hrun
      subst hrun
      exact ⟨by tr, by tr, hQ _ _ hfr hT1 hbpt' hbp1 hbp2 hM1 hI1⟩
  · rintro w le' m' ⟨s1, k, g, bs, bp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    apply wp_skip
    exact ⟨by tr, by tr, j - 1 - k, h6, s1, k, g, bs, bp, h1, h2, h3, h4, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14⟩

end NautyVerified.Proofs.RefineSg
