import NautyVerified.Proofs.Bestcell.Syntax
import NautyVerified.Proofs.Refine.WindowScan

/-!
# The word window of `bestcell_core`'s cell set

`wp_scanLo`, `wp_scanHi`: as `Refine.wp_scanLo` and `Refine.wp_scanHi`, for `bestcell_core`'s
`workset`, a temporary pointing at the words.
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Updatecan (tv)

variable {xi : ExternalCalls}

/-- `workset[a] == 0`, for `a` holding a word index `j < M`. -/
theorem eval_wsZero {le : temp_env} {m : mem} {bS : block} {wsw : Nat → Lib.Integers.int64}
    {M j : Nat} (hwp : PTree.get id.ws le = some (.Vptr bS Ptrofs.zero))
    (hwsA : ArrayAt m .Mint64 bS 0 (longs wsw) M) (hj : j < M) (hM : M < 2147483648)
    (a : expr) (ha : Exec.evalExpr ge empty_env le m a = some (.Vint (ir j))) (hty : typeof a = tint) :
    Exec.evalExpr ge empty_env le m (wsZero a) =
      some (Val.of_bool (decide (bv64 (wsw j) = bv64 (lr 0)))) := by
  have hl := Refine.load_ptr8 hwsA hj
  have hp : Exec.evalExpr ge empty_env le m
      (.Ebinop .Oadd (.Etempvar id.ws (tptr tulong)) a (tptr tulong)) =
      some (.Vptr bS (ptrTo 0 8 j)) := by
    rw [Exec.evalExpr, show Exec.evalExpr ge empty_env le m (.Etempvar id.ws (tptr tulong)) =
      some (.Vptr bS Ptrofs.zero) from hwp, ha, hty]
    simp only [typeof, cop]
    rw [add_ptrTo _ _ j (by omega), Set.sizeof_tulong]
    rfl
  have hd : Exec.evalExpr ge empty_env le m (wsAt a) = some (.Vlong (wsw j)) := by
    rw [Exec.evalExpr, hp]
    simp only [Exec.derefLoc, Cfrontend.Ctypes.access_mode]
    exact hl
  rw [wsZero, Exec.evalExpr, hd]
  simp only [Exec.evalExpr, typeof, cop, cast_int_long_ir (a := 0) ⟨by decide, by decide⟩, bv64_eq]

/-- `for (wlo = 0; workset[wlo] == 0; ++wlo) {}` stops at the first nonzero word `lo`. -/
theorem wp_scanLo {f : function} {Q : Post} {le : temp_env} {m : mem} {bS : block}
    {wsw : Nat → Lib.Integers.int64} {M lo : Nat}
    (hwp : PTree.get id.ws le = some (.Vptr bS Ptrofs.zero))
    (hwsA : ArrayAt m .Mint64 bS 0 (longs wsw) M) (hM : M < 2147483648) (hlo : lo < M)
    (hstop : bv64 (wsw lo) ≠ bv64 (lr 0)) (hgo : ∀ i < lo, bv64 (wsw i) = bv64 (lr 0))
    (hQ : ∀ le', PTree.get dense.id.wlo le' = some (.Vint (ir lo)) →
      (∀ z, z ≠ dense.id.wlo → PTree.get z le' = PTree.get z le) → Q.normal E0 empty_env le' m) :
    Wp xi ge f scanLo Q empty_env le m := by
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ j, j ≤ lo ∧ v = lo - j ∧
      PTree.get dense.id.wlo le' = some (.Vint (ir j)) ∧
      ∀ z, z ≠ dense.id.wlo → PTree.get z le' = PTree.get z le
  simp only [scanLo, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  refine wp_loop (I := I) (J := fun v t e' le' m' => ∃ v', v' < v ∧ I (v' + 1) t e' le' m'
      ∧ True) ?_ ?_ (n := lo)
    ⟨rfl, rfl, rfl, 0, Nat.zero_le _, by simp, by rw [temps_gss]; rfl, fun z hz => temps_gso _ _ hz⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj, rfl, hxj, ho⟩
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [eval_wsZero (by rw [ho _ (by decide)]; exact hwp) hwsA (by omega) hM (tv dense.id.wlo) hxj rfl]
    simp only [typeof, cop]
    by_cases hend : j = lo
    · subst hend
      simp only [hstop, decide_false]
      apply wp_break
      exact hQ le' hxj ho
    · simp only [hgo j (by omega), decide_true]
      apply wp_skip
      apply wp_skip
      exact ⟨lo - (j + 1), by omega, ⟨by simp, rfl, rfl, j, hj, by omega, hxj, ho⟩, True.intro⟩
  · rintro v t e' le' m' ⟨v', hv', ⟨rfl, rfl, rfl, j, hj, hv, hxj, ho⟩, -⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hxj, typeof, cop, ir_add]
    refine ⟨lo - (j + 1), by omega, by simp, rfl, rfl, j + 1, by omega, rfl, ?_, ?_⟩
    · rw [temps_gss]; push_cast; rfl
    · intro z hz; rw [temps_gso _ _ hz, ho z hz]

/-- `for (wn = m; workset[wn-1] == 0; --wn) {}` stops just above the last nonzero word. -/
theorem wp_scanHi {f : function} {Q : Post} {le : temp_env} {m : mem} {bS : block}
    {wsw : Nat → Lib.Integers.int64} {M hi : Nat}
    (hwp : PTree.get id.ws le = some (.Vptr bS Ptrofs.zero))
    (hwsA : ArrayAt m .Mint64 bS 0 (longs wsw) M) (hM : M < 2147483648) (_hm : dense.id.wn ≠ dense.id.m)
    (hmv : PTree.get dense.id.m le = some (.Vint (ir M)))
    (hhi : 0 < hi) (hhiM : hi ≤ M)
    (hstop : bv64 (wsw (hi - 1)) ≠ bv64 (lr 0))
    (hgo : ∀ i, hi ≤ i → i < M → bv64 (wsw i) = bv64 (lr 0))
    (hQ : ∀ le', PTree.get dense.id.wn le' = some (.Vint (ir hi)) →
      (∀ z, z ≠ dense.id.wn → PTree.get z le' = PTree.get z le) → Q.normal E0 empty_env le' m) :
    Wp xi ge f scanHi Q empty_env le m := by
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ j, hi ≤ j ∧ j ≤ M ∧ v = j - hi ∧
      PTree.get dense.id.wn le' = some (.Vint (ir j)) ∧
      ∀ z, z ≠ dense.id.wn → PTree.get z le' = PTree.get z le
  simp only [scanHi, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hmv, E0_append]
  refine wp_loop (I := I) (J := fun v t e' le' m' => ∃ v', v' < v ∧ I (v' + 1) t e' le' m'
      ∧ True) ?_ ?_ (n := M - hi)
    ⟨rfl, rfl, rfl, M, hhiM, Nat.le_refl _, rfl, temps_gss _ _ _, fun z hz => temps_gso _ _ hz⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj1, hj2, rfl, hxj, ho⟩
    wp_step; wp_step; wp_step
    apply wp_if_eval
    have hsub : Exec.evalExpr ge empty_env le' m'
        (.Ebinop .Osub (tv dense.id.wn) (ci 1 tint) tint) = some (.Vint (ir ((j - 1 : Nat) : Int))) := by
      simp only [Exec.evalExpr, hxj, typeof, cop, ir_sub]
      congr 3; omega
    rw [eval_wsZero (by rw [ho _ (by decide)]; exact hwp) hwsA (by omega) hM _ hsub rfl]
    simp only [typeof, cop]
    by_cases hend : j = hi
    · subst hend
      simp only [hstop, decide_false]
      apply wp_break
      exact hQ le' hxj ho
    · simp only [hgo (j - 1) (by omega) (by omega), decide_true]
      apply wp_skip
      apply wp_skip
      exact ⟨j - hi - 1, by omega, ⟨by simp, rfl, rfl, j, hj1, hj2, by omega, hxj, ho⟩, True.intro⟩
  · rintro v t e' le' m' ⟨v', hv', ⟨rfl, rfl, rfl, j, hj1, hj2, hv, hxj, ho⟩, -⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hxj, typeof, cop, ir_sub]
    refine ⟨j - 1 - hi, by omega, by simp, rfl, rfl, j - 1, by omega, by omega, rfl, ?_, ?_⟩
    · rw [temps_gss]; congr 3; omega
    · intro z hz; rw [temps_gso _ _ hz, ho z hz]

end NautyVerified.Proofs.Bestcell
