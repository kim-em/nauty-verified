import NautyVerified.Proofs.Sparse.RefineSg.C.Phases
import NautyVerified.Proofs.Sparse.RefineSg.C.Init

/-!
# Taking the splitter off the queue

`wp_first`: `for (i = 0; i < nactive && i < 10; ++i) if (ptn[act[i]] <= level) break;`
leaves `i` at `firstTrivial`'s index, or `min nactive 10`. `wp_sel`: the selection runs
`selectSt`. `wp_del`: `NV_SGDEL(isplit)` clears its bit.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base)

variable {xi : ExternalCalls} {ge : genv}

theorem find_range {p : Nat → Bool} {i k : Nat} (hi : i < k) (hp : p i = true)
    (hlt : ∀ j < i, p j = false) : (List.range k).find? p = some i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.find?_append]
    by_cases h : i < k
    · rw [ih h]; rfl
    · have : i = k := by omega
      subst this
      have : (List.range i).find? p = none :=
        List.find?_eq_none.2 (fun x hx => by simp [hlt x (List.mem_range.1 hx)])
      rw [this]; simp [hp]

theorem find_range_none {p : Nat → Bool} {k : Nat} (hlt : ∀ j < k, p j = false) :
    (List.range k).find? p = none :=
  List.find?_eq_none.2 (fun x hx => by simp [hlt x (List.mem_range.1 hx)])

theorem first_some {P : Par} {s : St} {i : Nat} (h : Sparse.RefineSg.firstTrivial P s = some i) :
    i < min s.nactive 10 := by
  unfold Sparse.RefineSg.firstTrivial at h
  exact List.mem_range.1 (List.mem_of_find?_eq_some h)

/-- `ptn[act[i]]`. -/
theorem eval_ptnAct {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) {y : ident} {i : Nat} (hi : i < s.nactive)
    (hit : PTree.get y le = some (.Vint (ir i))) :
    Exec.evalExpr ge e le m (ix sparse.id.«ptn» (ix sparse.id.«act» (tv y))) =
      some (.Vint (ir (s.ptn (s.act i).toNat))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hia : i < C.P.n := by have := hI.nact; omega
  have ha := hI.act i hi
  have hact : Exec.evalExpr ge e le m (ix sparse.id.«act» (tv y)) =
      some (.Vint (ir ((s.act i).toNat : Nat))) := by
    rw [eval_ix hM.aq hn hF.aq hia (by simp only [Exec.evalExpr, hit]) rfl]
    simp only [RefineCells.I32, Int.toNat_of_nonneg ha.1]
  rw [eval_ix hM.ptn hn hF.ptn (c := (s.act i).toNat) (by omega) hact rfl]

theorem wp_first {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hQ : ∀ le', Frame [sparse.id.«i», idOf 705] le le' →
      PTree.get sparse.id.«i» le' =
        some (.Vint (ir ((Sparse.RefineSg.firstTrivial C.P s).getD (min s.nactive 10) : Nat))) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) firstLoop) Q empty_env le m := by
  have hna := hI.nact
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  let p := fun i => decide (s.ptn (s.act i).toNat ≤ C.P.level)
  have hft : Sparse.RefineSg.firstTrivial C.P s = (List.range (min s.nactive 10)).find? p := rfl
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ i, i ≤ min s.nactive 10 ∧ v = 10 - i ∧ (∀ j < i, p j = false) ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧ Frame [sparse.id.«i», idOf 705] le le'
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ i, i < min s.nactive 10 ∧ v = 10 - i ∧ (∀ j < i + 1, p j = false) ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧ Frame [sparse.id.«i», idOf 705] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_
    (n := 10 - 0) ⟨rfl, rfl, rfl, 0, Nat.zero_le _, rfl, fun j hj => by omega, temps_gss _ _ _,
      Frame.set' (Frame.refl _ _) (by simp) _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, i, hi1, rfl, hlt, hit, hfr⟩
    have hF' := hF.frame hfr
    have hT' := hT.frame hfr
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_if_eval
    simp only [Exec.evalExpr, hit, hT'.nactive, typeof, cop]
    rw [ir_lt (a := (i : Int)) (b := (s.nactive : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hfr1 : ∀ x : val, Frame [sparse.id.«i», idOf 705] le (PTree.set (idOf 705) x le') :=
      fun x => Frame.set' hfr (by simp) x
    have hit1 : ∀ x : val, PTree.get sparse.id.«i» (PTree.set (idOf 705) x le') = some (.Vint (ir i)) :=
      fun x => by rw [temps_gso (i := sparse.id.«i») (j := idOf 705)]; exact hit
    by_cases hc : i < min s.nactive 10
    · simp only [show (i : Int) < s.nactive by omega, decide_true, ite_true]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, hit, typeof, cop]
      rw [ir_lt (a := (i : Int)) (b := 10) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
      simp only [cast_bool, decide_eq_true (show (i : Int) < 10 by omega), E0_append]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, ite_true]
      apply wp_skip
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_if_eval
      rw [Exec.evalExpr, eval_ptnAct (hF.frame (hfr1 _)) hM hD hI (by omega) (hit1 _)]
      simp only [Exec.evalExpr]
      rw [temps_gso (i := sparse.id.«level») (j := idOf 705), hF'.level]
      simp only [typeof, cop]
      rw [ir_lt hD.lev (hI.ptn _)]
      by_cases hp : s.ptn (s.act i).toNat ≤ C.P.level
      · rw [ite_eq_left (by simp; omega)]
        apply wp_break
        have hf : Sparse.RefineSg.firstTrivial C.P s = some i := by
          rw [hft]; exact find_range hc (by simp [p, hp]) hlt
        simp only [E0_append]
        exact hQ _ (hfr1 _) (by rw [hf]; exact hit1 _)
      · rw [ite_eq_right (by simp; omega)]
        apply wp_skip
        refine ⟨by simp, rfl, rfl, i, hc, rfl, fun j hj => ?_, hit1 _, hfr1 _⟩
        rcases Nat.lt_or_ge j i with h | h
        · exact hlt j h
        · have : j = i := by omega
          subst this; simp [p, hp]
    · have hf : Sparse.RefineSg.firstTrivial C.P s = none := by
        rw [hft]; exact find_range_none (fun j hj => hlt j (by omega))
      have hgd : (Sparse.RefineSg.firstTrivial C.P s).getD (min s.nactive 10) = i := by
        rw [hf]; simp; omega
      by_cases hna' : i < s.nactive
      · simp only [show (i : Int) < s.nactive by omega, decide_true, ite_true]
        apply wp_seq; simp only [seqPost, Post.after]
        apply wp_skip
        apply wp_set_eval
        simp only [Exec.evalExpr, hit, typeof, cop]
        rw [ir_lt (a := (i : Int)) (b := 10) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
        simp only [cast_bool, decide_eq_false (show ¬ (i : Int) < 10 by omega), E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, Bool.false_eq_true, ite_false]
        apply wp_break
        simp only [E0_append]
        exact hQ _ (hfr1 _) (by rw [hgd]; exact hit1 _)
      · simp only [show ¬ (i : Int) < s.nactive by omega, decide_false, Bool.false_eq_true, ite_false]
        apply wp_set_eval
        simp only [Exec.evalExpr, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
        apply wp_break
        simp only [E0_append]
        exact hQ _ (hfr1 _) (by rw [hgd]; exact hit1 _)
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, i, hi1, rfl, hlt, hit, hfr⟩
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hit, typeof, cop, ir_add]
    refine ⟨10 - (i + 1), by omega, by simp, rfl, rfl, i + 1, by omega, rfl, hlt, ?_, Frame.set' hfr (by simp) _⟩
    rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]

end NautyVerified.Proofs.RefineSg
