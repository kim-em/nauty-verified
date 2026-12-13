import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Sort
import NautyVerified.Proofs.Sparse.Refine.Trivial.Part

/-!
# Sorting the touched cells by a scan of the marks

The optimized `refine_sg` (track 1, `experiments/optimization/c_source.py`, candidate
`sgscan`) puts the touched cells in order without `sortints` when there are many of them:

```
if (hitcells >= (n >> 4))
{
    k = 0;
    lj = vmark1_val;
    for (j = 0; j < n; ++j)
        if (vmark1[j] == lj) { HITCELL[k] = j; ++k; }
}
else sortints(HITCELL,hitcells);
```

The touched cells are exactly the vertices marked with the current `vmark1_val`, so the
scan writes them in increasing order, which is `sortCells` of the touched list
(`scanTo_eq_sortCells`). `wp_sortOrScan` has the same postcondition as `wp_sortHitcell`.
-/

namespace NautyVerified.Proofs.Sparse.Refine.Nontrivial

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse NautyVerified.Proofs.Sparse.Refine
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Sparse.Refine.Trivial (wp_if_ob eval_binop eval_tv eval_inc eval_mk1
  eval_val1 eq_marks mc1_pos)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells sortCells_perm sortCells_order)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls} {n : Nat} {L : Loc} {G : Hex.SparseGraph n} {S : Scr}

/-! ## The scan's list -/

/-- The members of `X` below `p`, in increasing order. -/
def scanTo (X : Array Nat) (p : Nat) : List Nat :=
  (List.range p).filter fun k => decide (k ∈ X.toList)

theorem scanTo_succ (X : Array Nat) (p : Nat) :
    scanTo X (p + 1) = scanTo X p ++ (if p ∈ X.toList then [p] else []) := by
  simp only [scanTo, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split <;> simp_all

theorem scanTo_length_le (X : Array Nat) (p : Nat) : (scanTo X p).length ≤ p := by
  have := List.length_filter_le (fun k => decide (k ∈ X.toList)) (List.range p)
  simpa [scanTo] using this

/-- Two strictly increasing lists with the same members are equal. -/
theorem eq_of_lt_mem : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: _, [], _, _, h => absurd ((h a).1 (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (List.mem_cons_self ..)) with e | e
      · exact e
      · have h1 := h₂.1 a e
        rcases List.mem_cons.1 ((h b).2 (List.mem_cons_self ..)) with e' | e'
        · omega
        · have := h₁.1 b e'; omega
    subst hab
    rw [eq_of_lt_mem h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩]
    · rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
      · have := h₁.1 x hx; omega
      · exact e
    · rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
      · have := h₂.1 x hx; omega
      · exact e

theorem scanTo_eq_sortCells {X : Array Nat} (hnd : X.toList.Nodup)
    (hXv : ∀ k ∈ X.toList, k < n) : scanTo X n = (sortCells X).toList := by
  have hp := sortCells_perm X
  apply eq_of_lt_mem
  · exact List.Pairwise.filter _ (List.pairwise_lt_range)
  · have hnd' := hp.nodup_iff.2 hnd
    exact ((sortCells_order X).and hnd').imp fun ⟨h1, h2⟩ => by omega
  · intro x
    simp only [scanTo, List.mem_filter, List.mem_range, decide_eq_true_eq, hp.mem_iff]
    exact ⟨fun h => h.2, fun h => ⟨hXv x h, h⟩⟩

theorem getElem!_append_lt {l : List Nat} {p i : Nat} (h : i < l.length) :
    (l ++ [p])[i]! = l[i]! := by
  rw [getElem!_pos (l ++ [p]) i (by simp; omega), getElem!_pos l i h, List.getElem_append_left h]

theorem getElem!_append_eq (l : List Nat) (p : Nat) : (l ++ [p])[l.length]! = p := by simp

/-! ## The scan loop -/

theorem eq_si (ce : Cfrontend.Ctypes.composite_env) (m : mem) (a b : Cfrontend.Ctypes.attr)
    (x y : Lib.Integers.int) :
    Cfrontend.Cop.sem_binary_operation ce .Oeq (.Vint x) (Cfrontend.Ctypes.Tint .I16 .Signed a)
      (.Vint y) (Cfrontend.Ctypes.Tint .I32 .Signed b) m =
      some (Val.of_bool (Lib.Integers.Int.eq x y)) := rfl

theorem wp_scanLoop {Q : Post} {le : temp_env} {m : mem} {t : RefineSt n} {X : Array Nat}
    (hok : Ok n L) (hm : Mem m L G t S) (ht : Tmp le L t)
    (hmk : ∀ k < n, (S.mk1 k = S.st1 ↔ k ∈ X.toList))
    (hk : PTree.get id.«k» le = some (.Vint (ir 0)))
    (hj : PTree.get id.«j» le = some (.Vint (ir 0)))
    (hlj : PTree.get id.«lj» le = some (.Vint (ir S.st1)))
    (hQ : ∀ le' m' w, Mem m' L G t { S with w4 := w } →
      (∀ i < (scanTo X n).length, w i = .Vint (ir (scanTo X n)[i]!)) → Frame L m m' →
      (∀ x, x ∉ [id.«j», id.«k»] → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge F (.Sloop
        (.Ssequence
          (sk (.Sifthenelse (.Ebinop .Olt (tv id.«j») (tv id.«n») tint) .Sskip .Sbreak))
          (sk (.Sifthenelse
            (.Ebinop .Oeq (mk id.«nausparse:vmark1» (tv id.«j»)) (tv id.«lj») tint)
            (.Ssequence (sk (.Sassign (gix id.«nausparse:work4» (tv id.«k»)) (tv id.«j»)))
              (sk (.Sset id.«k» (.Ebinop .Oadd (tv id.«k») (ci 1 tint) tint))))
            .Sskip)))
        (sk (.Sset id.«j» (.Ebinop .Oadd (tv id.«j») (ci 1 tint) tint)))) Q empty_env le m := by
  have hnl := hok.nlt
  have hc4 := hok.c4
  have hmc := hok.mc1
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ p w, p ≤ n ∧ v = n - p ∧ Mem m' L G t { S with w4 := w } ∧
      (∀ i < (scanTo X p).length, w i = .Vint (ir (scanTo X p)[i]!)) ∧ Frame L m m' ∧
      PTree.get id.«j» le' = some (.Vint (ir p)) ∧
      PTree.get id.«k» le' = some (.Vint (ir (scanTo X p).length)) ∧
      ∀ x, x ∉ [id.«j», id.«k»] → PTree.get x le' = PTree.get x le
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ p w, p < n ∧ v = n - p ∧ Mem m' L G t { S with w4 := w } ∧
      (∀ i < (scanTo X (p + 1)).length, w i = .Vint (ir (scanTo X (p + 1))[i]!)) ∧ Frame L m m' ∧
      PTree.get id.«j» le' = some (.Vint (ir p)) ∧
      PTree.get id.«k» le' = some (.Vint (ir (scanTo X (p + 1)).length)) ∧
      ∀ x, x ∉ [id.«j», id.«k»] → PTree.get x le' = PTree.get x le
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := n - 0)
    ⟨rfl, rfl, 0, S.w4, Nat.zero_le _, rfl, hm, fun i hi => by simp [scanTo] at hi, Frame.refl _ _,
      hj, by simpa [scanTo] using hk, fun _ _ => rfl⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, p, w, hpn, rfl, hm', hw, hf, hj', hk', ho⟩
    have ht' : Tmp le' L t := ht.frame ho (by decide)
    have hlj' : PTree.get id.«lj» le' = some (.Vint (ir S.st1)) := by rw [ho _ (by decide)]; exact hlj
    wp_step; wp_step; wp_step
    refine wp_if_ob (b := decide (p < n)) ?_ rfl ?_
    · rw [eval_binop (eval_tv hj') (eval_tv ht'.n)]
      simp only [typeof, cop]
      rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      simp
    by_cases hp : p < n
    · simp only [hp, decide_true, ite_true]
      apply wp_skip
      wp_step; wp_step
      have hmb : 0 ≤ S.mk1 p ∧ S.mk1 p ≤ S.st1 := hm'.k1.bounds p (by omega)
      have hv32 : S.st1 ≤ 32000 := hm'.k1.val32
      refine wp_if_ob (b := decide (S.mk1 p = S.st1)) ?_ rfl ?_
      · rw [eval_binop (eval_mk1 hok hm' (eval_tv hj') rfl (by omega)) (eval_tv hlj')]
        simp only [typeof, eq_si]
        rw [eq_marks hmb.1 (by omega) (by omega) (by omega)]
      have hsucc := scanTo_succ X p
      have hlen := scanTo_length_le X p
      by_cases hmark : S.mk1 p = S.st1
      · have hpX : p ∈ X.toList := (hmk p hp).1 hmark
        simp only [hpX, ite_true] at hsucc
        simp only [hmark, decide_true, ite_true]
        wp_step; wp_step; wp_step
        refine wp_storeHitcell hok hm' (eval_tv hk') rfl (by omega) (eval_tv hj') rfl ?_
        intro m'' hm'' hf'
        wp_step; wp_step
        apply wp_set_eval
        rw [eval_inc hk']
        dsimp only
        refine ⟨by simp, rfl, p, upd w (scanTo X p).length (.Vint (ir p)), hp, rfl, hm'', ?_,
          hf.trans hf', ?_, ?_, ?_⟩
        · intro i hi
          rw [hsucc] at hi ⊢
          simp only [List.length_append, List.length_singleton] at hi
          by_cases he : i = (scanTo X p).length
          · subst he; simp only [upd, ite_true]; rw [getElem!_append_eq]
          · simp only [upd, he, ite_false]
            rw [getElem!_append_lt (by omega)]; exact hw i (by omega)
        · rw [temps_gso _ _ (by decide)]; exact hj'
        · rw [temps_gss, hsucc]; simp
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
          rw [temps_gso _ _ hx.2]; exact ho x (by simp; exact hx)
      · have hpX : p ∉ X.toList := fun h => hmark ((hmk p hp).2 h)
        simp only [hpX, ite_false, List.append_nil] at hsucc
        simp only [hmark, decide_false, Bool.false_eq_true, ite_false]
        apply wp_skip
        refine ⟨by simp, rfl, p, w, hp, rfl, hm', by rw [hsucc]; exact hw, hf, hj',
          by rw [hsucc]; exact hk', ho⟩
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      have hpn' : p = n := by omega
      subst hpn'
      exact hQ le' m' w hm' hw hf ho
  · rintro v tr e' le' m' ⟨rfl, rfl, p, w, hp, rfl, hm', hw, hf, hj', hk', ho⟩
    wp_step; wp_step
    apply wp_set_eval
    rw [eval_inc hj']
    dsimp only
    refine ⟨n - (p + 1), by omega, ?_⟩
    refine ⟨by simp, rfl, p + 1, w, by omega, rfl, hm', hw, hf, ?_, ?_, ?_⟩
    · rw [temps_gss]; push_cast; rfl
    · rw [temps_gso _ _ (by decide)]; exact hk'
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [temps_gso _ _ hx.1]; exact ho x (by simp; exact hx)

/-! ## The sort or the scan -/

theorem wp_sortOrScan {Q : Post} {le : temp_env} {m : mem} {t : RefineSt n} {X : Array Nat}
    (hok : Ok n L) (hm : Mem m L G t S) (ht : Tmp le L t) (hX1 : 0 < X.size) (hXn : X.size ≤ n)
    (hw : ∀ i < X.size, S.w4 i = .Vint (ir X[i]!)) (hXv : ∀ i < X.size, X[i]! < n)
    (hnd : X.toList.Nodup) (hhc : PTree.get id.«hitcells» le = some (.Vint (ir X.size)))
    (hmk : ∀ k < n, (S.mk1 k = S.st1 ↔ k ∈ X.toList))
    (hQ : ∀ le' m' w, Mem m' L G t { S with w4 := w } →
      (∀ i < X.size, w i = .Vint (ir (sortCells X)[i]!)) → Frame L m m' →
      (∀ x, x ∉ [id.«j», id.«k», id.«lj»] → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge F sortOrScan Q empty_env le m := by
  have hnl := hok.nlt
  have hXv' : ∀ k ∈ X.toList, k < n := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have := hXv i (by simpa using hi)
    rwa [getElem!_pos X i (by simpa using hi)] at this
  have hshr : Lib.Integers.Int.shr (ir (n : Int)) (ir 4) = ir ((n / 16 : Nat) : Int) := by
    rw [show (ir 4 : Lib.Integers.int) = ir ((4 : Nat) : Int) from rfl, ir_shr 4 ⟨by omega, by omega⟩ (by decide)]
    congr 1
  have h4 : Lib.Integers.Int.ltu (ir 4) Lib.Integers.Int.iwordsize = true := by decide
  apply wp_if_eval
  simp only [Exec.evalExpr, hhc, ht.n, typeof, cop, hshr, h4, ite_true]
  rw [ir_lt (a := (X.size : Int)) (b := ((n / 16 : Nat) : Int)) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩]
  by_cases hbig : n / 16 ≤ X.size
  · rw [show decide ((X.size : Int) < ((n / 16 : Nat) : Int)) = false from decide_eq_false (by omega)]
    simp (config := {decide := true}) only [cop, ite_true]
    simp only [scanSt, sk]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Trivial.eval_val1 hm]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    have ht2 : Tmp (PTree.set id.«j» (.Vint (ir 0)) (PTree.set id.«lj» (.Vint (ir S.st1))
        (PTree.set id.«k» (.Vint (ir 0)) le))) L t :=
      ht.frame (ws := [id.«j», id.«k», id.«lj»]) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [temps_gso _ _ hx.1, temps_gso _ _ hx.2.2, temps_gso _ _ hx.2.1]) (by decide)
    refine wp_scanLoop hok hm ht2 hmk
      (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _)
      (by rw [temps_gso _ _ (by decide), temps_gss]) ?_
    intro le' m' w hm' hw' hf' ho'
    have heq := scanTo_eq_sortCells hnd hXv'
    refine hQ le' m' w hm' (fun i hi => ?_) hf' (fun x hx => ?_)
    · have hl : (scanTo X n).length = X.size := by
        rw [heq, (sortCells_perm X).length_eq]; simp
      have := hw' i (by omega)
      rw [this, heq]
      congr 3
      rw [getElem!_pos (sortCells X).toList i (by rw [← heq]; omega),
        getElem!_pos (sortCells X) i (by
          have := (sortCells_perm X).length_eq; simp at this; omega)]
      simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [ho' x (by simp; exact ⟨hx.1, hx.2.1⟩), temps_gso _ _ hx.1, temps_gso _ _ hx.2.2,
        temps_gso _ _ hx.2.1]
  · rw [show decide ((X.size : Int) < ((n / 16 : Nat) : Int)) = true from decide_eq_true (by omega)]
    simp (config := {decide := true}) only [cop, ite_false]
    wp_step; wp_step
    refine wp_sortHitcell hok hm hX1 hXn hw hXv hnd hhc ?_
    intro m' w hm' hw' hf'
    exact hQ le m' w hm' hw' hf' fun _ _ => rfl

end NautyVerified.Proofs.Sparse.Refine.Nontrivial
