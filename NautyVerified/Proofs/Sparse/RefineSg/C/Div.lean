import NautyVerified.Proofs.Sparse.RefineSg.C.Select

/-!
# The divisions

`wp_div`: `if (trivsplit)` (each hit cell split by `trivCell`) `else` (each hit cell split
by `ntCell`: the counts' runs, `sortindirect`, the fragments, the biggest fragment kept out
of the queue) runs `divide`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base)

variable {xi : ExternalCalls}

/-- What a cell's division `S` (at `hcl[i]`) must do: run the model's cell step. -/
def CellSpec (xi : ExternalCalls) (S : statement) (triv : Bool) : Prop :=
  ∀ (f : function) (Q : Post) (le : temp_env) (m : mem) (C : Ctx) (s : St) (i hc : Nat) (s' : St),
    Fix C le → MemOk C m s → Dims C.P → StT le s → Inv C.P s → hc ≤ C.P.n →
    (∀ k < hc, 0 ≤ s.hcl k ∧ s.hcl k < C.P.n) → i < hc →
    PTree.get sparse.id.«i» le = some (.Vint (ir i)) →
    PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc)) →
    (if triv then Sparse.RefineSg.trivCell C.P (s.hcl i).toNat s
      else Sparse.RefineSg.ntCell C.P (s.hcl i).toNat s) = some s' →
    (∀ le' m', Fix C le' → StT le' s' →
      PTree.get sparse.id.«i» le' = PTree.get sparse.id.«i» le →
      PTree.get sparse.id.«hitcells» le' = PTree.get sparse.id.«hitcells» le →
      MemOk C m' s' → Q.normal E0 empty_env le' m') →
    Wp xi sge f S Q empty_env le m

/-- `for (i = 0; i < hitcells; ++i) S`, from `i`. -/
theorem wp_divLoop {S : statement} {triv : Bool} (hS : CellSpec xi S triv)
    {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    {hc : Nat} (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc))) (hcn : hc ≤ C.P.n)
    (hcl : ∀ i < hc, 0 ≤ s.hcl i ∧ s.hcl i < C.P.n)
    (hit : PTree.get sparse.id.«i» le = some (.Vint (ir 0)))
    {s' : St} (hd : Sparse.RefineSg.divide C.P triv hc 0 hc s = some s')
    (hQ : ∀ le' m', Fix C le' → StT le' s' → MemOk C m' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f (.Sloop (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«hitcells») tint) .Sskip .Sbreak))
      S) (incr sparse.id.«i»)) Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (i : Nat) (s1 : St), i ≤ hc ∧ w = hc - i ∧
      Sparse.RefineSg.divide C.P triv (hc - i) i hc s1 = some s' ∧ Inv C.P s1 ∧
      (∀ i < hc, 0 ≤ s1.hcl i ∧ s1.hcl i < C.P.n) ∧ Fix C le' ∧ StT le' s1 ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) ∧ MemOk C m' s1
  let J := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (i : Nat) (s1 : St), i < hc ∧ w = hc - i ∧
      Sparse.RefineSg.divide C.P triv (hc - (i + 1)) (i + 1) hc s1 = some s' ∧ Inv C.P s1 ∧
      (∀ i < hc, 0 ≤ s1.hcl i ∧ s1.hcl i < C.P.n) ∧ Fix C le' ∧ StT le' s1 ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧
      PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) ∧ MemOk C m' s1
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := hc - 0)
    ⟨rfl, rfl, 0, s, Nat.zero_le _, rfl, hd, hI, hcl, hF, hT, hit, hhc, hM⟩
  · rintro w t e' le' m' ⟨rfl, rfl, i, s1, hi, rfl, hrun, hI1, hcl1, hF1, hT1, hit1, hhc1, hM1⟩
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hit1, hhc1, typeof, cop]
    rw [ir_lt (a := (i : Int)) (b := (hc : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hlt : i < hc
    · simp only [show (i : Int) < hc by omega, decide_true, ite_true]
      apply wp_skip
      rw [show hc - i = (hc - (i + 1)) + 1 by omega] at hrun
      simp only [Sparse.RefineSg.divide, if_pos hlt] at hrun
      split at hrun
      · cases hrun
      · rename_i s2 hs2
        refine hS f _ le' m' C s1 i hc s2 hF1 hM1 hD hT1 hI1 hcn hcl1 hlt hit1 hhc1 hs2 ?_
        intro le2 m2 hF2 hT2 hi2 hh2 hM2
        have hv : (s1.hcl i).toNat < C.P.n := by have := hcl1 i hlt; omega
        obtain ⟨hI2, hcl2⟩ := cell_facts hD hI1 triv hv hs2
        exact ⟨by simp, rfl, i, s2, hlt, rfl, hrun, hI2, by rw [hcl2]; exact hcl1, hF2, hT2,
          hi2.trans hit1, hh2.trans hhc1, hM2⟩
    · simp only [show ¬ (i : Int) < hc by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      obtain rfl : i = hc := by omega
      simp only [Nat.sub_self, Sparse.RefineSg.divide, Option.some.injEq] at hrun
      subst hrun
      exact hQ _ _ hF1 hT1 hM1
  · rintro w t e' le' m' ⟨rfl, rfl, i, s1, hi, rfl, hrun, hI1, hcl1, hF1, hT1, hit1, hhc1, hM1⟩
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hit1, typeof, cop, ir_add]
    refine ⟨hc - (i + 1), by omega, by simp, rfl, i + 1, s1, by omega, rfl, hrun, hI1, hcl1,
      hF1.frame (xs := [sparse.id.«i»]) (by frm), hT1.frame (xs := [sparse.id.«i»]) (by frm), ?_,
      by tget; exact hhc1, hM1⟩
    rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]

theorem wp_trivCell : CellSpec xi trivCellS true := by
  sorry

theorem wp_ntCell : CellSpec xi ntCellS false := by
  sorry

theorem wp_div {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    {triv : Bool} {hc : Nat}
    (htv : PTree.get sparse.id.«trivsplit» le = some (Val.of_bool triv))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc))) (hcn : hc ≤ C.P.n)
    (hcl : ∀ i < hc, 0 ≤ s.hcl i ∧ s.hcl i < C.P.n)
    {s' : St} (hd : Sparse.RefineSg.divide C.P triv hc 0 hc s = some s')
    (hQ : ∀ le' m', Fix C le' → StT le' s' → MemOk C m' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f (sk divS) Q empty_env le m := by
  adv
  apply wp_if_eval
  cases triv
  · simp only [Exec.evalExpr, htv, typeof, bool_val_of_bool, Bool.false_eq_true, ite_false]
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr]
    exact wp_divLoop wp_ntCell (hF.frame (xs := [sparse.id.«i»]) (by frm)) hM hD
      (hT.frame (xs := [sparse.id.«i»]) (by frm)) hI (by tget; exact hhc) hcn hcl (by tget) hd hQ
  · simp only [Exec.evalExpr, htv, typeof, bool_val_of_bool, ite_true]
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr]
    exact wp_divLoop wp_trivCell (hF.frame (xs := [sparse.id.«i»]) (by frm)) hM hD
      (hT.frame (xs := [sparse.id.«i»]) (by frm)) hI (by tget; exact hhc) hcn hcl (by tget) hd hQ

end NautyVerified.Proofs.RefineSg
