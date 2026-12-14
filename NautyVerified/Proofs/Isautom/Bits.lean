import NautyVerified.Proofs.Isautom.Syntax
import NautyVerified.Proofs.Isautom.Lowbit
import NautyVerified.Proofs.Graph.Rows
import NautyVerified.Logic.Ints
import NautyVerified.Proofs.Nextelement.Body

/-!
# The last element of a setword, in Clight

`wp_low`: from `setwd` holding a nonzero word `Y` with last element `c`,
`x = (setwd & (0 - setwd)) - 1; b = 63;` and the count loop `tzLoop` set `b`
to `c`, then `rest` runs.
-/

namespace NautyVerified.Proofs.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Set (sk pv isElement)

variable {xi : ExternalCalls}

theorem sem_sub_l1 (ce : Cfrontend.Ctypes.composite_env) (m : mem) (u : Lib.Integers.int64) :
    Cfrontend.Cop.sem_binary_operation ce .Osub (.Vlong u) tulong (.Vint (ir 1)) tint m =
      some (.Vlong (Lib.Integers.Int64.sub u (lr 1))) := by
  rw [← cast_int_long_ir (a := 1) ⟨by decide, by decide⟩]; rfl

theorem sem_sub_0l (ce : Cfrontend.Ctypes.composite_env) (m : mem) (u : Lib.Integers.int64) :
    Cfrontend.Cop.sem_binary_operation ce .Osub (.Vint (ir 0)) tint (.Vlong u) tulong m =
      some (.Vlong (Lib.Integers.Int64.sub (lr 0) u)) := by
  rw [← cast_int_long_ir (a := 0) ⟨by decide, by decide⟩]; rfl

theorem sem_and_ll (ce : Cfrontend.Ctypes.composite_env) (m : mem) (u v : Lib.Integers.int64) :
    Cfrontend.Cop.sem_binary_operation ce .Oand (.Vlong u) tulong (.Vlong v) tulong m =
      some (.Vlong (Int64.and u v)) := rfl

theorem bv64_lr0 : bv64 (lr 0) = 0 := rfl
theorem bv64_lr1 : bv64 (lr 1) = 1#64 := rfl

/-- `while (x != 0) { x &= x - 1; --b; }` from the count word of `c` up to `B`. -/
theorem wp_tzLoop {f : function} {Q : Post} {le : temp_env} {m : mem}
    {X : Lib.Integers.int64} {c B : Nat} (hx : PTree.get id.x le = some (.Vlong X))
    (hb : PTree.get id.b le = some (.Vint (ir (B : Int)))) (hinv : TzInv (bv64 X) c B)
    (hQ : ∀ le', PTree.get id.b le' = some (.Vint (ir (c : Int))) →
      (∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le' = PTree.get y le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f tzLoop Q empty_env le m := by
  have nxb : id.x ≠ id.b := by decide
  let Oth := fun le' : temp_env => ∀ z, z ≠ id.x → z ≠ id.b → PTree.get z le' = PTree.get z le
  let I := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ (X : Lib.Integers.int64) (B : Nat), k = B - c ∧
      PTree.get id.x le' = some (.Vlong X) ∧ PTree.get id.b le' = some (.Vint (ir (B : Int))) ∧
      TzInv (bv64 X) c B ∧ Oth le'
  refine wp_loop (I := I) (J := fun k t e' le' m' => ∃ k', k' < k ∧ I k' t e' le' m') ?_ ?_
    (n := B - c) ⟨rfl, rfl, rfl, X, B, rfl, hx, hb, hinv, fun _ _ _ => rfl⟩
  · rintro k t e' le' m' ⟨rfl, rfl, rfl, X, B, rfl, hx, hb, hinv, ho⟩
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hx, typeof, cop, cast_int_long_ir (a := 0) ⟨by decide, by decide⟩,
      bv64_eq]
    by_cases hz : bv64 X = bv64 (lr 0)
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      apply wp_break
      rw [bv64_lr0] at hz
      have hB := tz_done hinv hz
      subst hB
      exact hQ le' hb ho
    · simp only [hz, decide_false, Bool.not_false, ite_true]
      apply wp_skip
      rw [bv64_lr0] at hz
      obtain ⟨hcB, hinv'⟩ := tz_step hinv hz
      wp_step; wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, hx, typeof, sem_sub_l1, sem_and_ll]
      wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gso _ _ (Ne.symm nxb), hb, typeof, cop, ir_sub]
      refine ⟨B - 1 - c, by omega, by simp, rfl, rfl,
        Int64.and X (Lib.Integers.Int64.sub X (lr 1)), B - 1, rfl, ?_, ?_, ?_, ?_⟩
      · rw [temps_gso _ _ nxb, temps_gss]
      · rw [temps_gss]; congr 3; omega
      · rw [bv64_and, bv64_sub, bv64_lr1]; exact hinv'
      · intro z h1 h2
        rw [temps_gso _ _ h2, temps_gso _ _ h1]; exact ho z h1 h2
  · rintro k t e' le' m' hJ
    apply wp_skip
    simpa using hJ

/-- `low`: `b` becomes the last element `c` of the nonzero word in `setwd`, then `rest`. -/
theorem wp_low {f : function} {Q : Post} {le : temp_env} {m : mem} {Y : Lib.Integers.int64}
    {c : Nat} (hY : PTree.get id.setwd le = some (.Vlong Y)) (hc : IsLast (bv64 Y) c)
    (hQ : ∀ le', PTree.get id.b le' = some (.Vint (ir (c : Int))) →
      (∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le' = PTree.get y le) →
      Wp xi ge f rest Q empty_env le' m) :
    Wp xi ge f low Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hY, typeof, sem_sub_0l, sem_and_ll, sem_sub_l1]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  let X0 := Lib.Integers.Int64.sub (Int64.and Y (Lib.Integers.Int64.sub (lr 0) Y)) (lr 1)
  let le0 := PTree.set id.b (.Vint (ir 63)) (PTree.set id.x (.Vlong X0) le)
  have ho0 : ∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le0 = PTree.get y le := fun y h1 h2 => by
    simp only [le0]; rw [temps_gso _ _ h2, temps_gso _ _ h1]
  have hinv : TzInv (bv64 X0) c 63 := by
    have := tz_start hc
    simp only [X0, bv64_sub, bv64_and, bv64_lr0, bv64_lr1]
    exact this
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_tzLoop (le := le0) (X := X0) (B := 63)
    (by simp only [le0]; rw [temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _) hinv ?_
  intro le1 hb1 ho1
  refine hQ le1 hb1 fun y h1 h2 => by rw [ho1 y h1 h2, ho0 y h1 h2]

end NautyVerified.Proofs.Isautom
