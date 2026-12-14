import NautyVerified.Proofs.Isautom.Syntax
import NautyVerified.Proofs.Isautom.Lowbit
import NautyVerified.Proofs.Graph.Rows
import NautyVerified.Logic.Ints
import NautyVerified.Proofs.Nextelement.Body

/-!
# The halving search, in Clight

`wp_clz`: from `setwd` holding a nonzero word `Y`, `clz` sets `b` to `clzOf Y`
and runs `rest`.
-/

namespace NautyVerified.Proofs.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Set (sk pv isElement)

variable {xi : ExternalCalls}

theorem eval_hiZero {le : temp_env} {m : mem} {X : Lib.Integers.int64}
    (hx : PTree.get id.x le = some (.Vlong X)) (K : Int) :
    Exec.evalExpr ge empty_env le m (hiZero K) =
      some (Val.of_bool (decide (bv64 X &&& BitVec.ofInt 64 K = 0))) := by
  simp only [Exec.evalExpr, hx, typeof, cop, bv64_eq, bv64_and, bv64_repr, intOfZ_zOfInt]
  rfl

/-- One halving step. -/
theorem wp_cstep {f : function} {Q : Post} {le : temp_env} {m : mem} (K : Int) (s : Nat)
    {X : Lib.Integers.int64} {B : Nat} (hx : PTree.get id.x le = some (.Vlong X))
    (hb : PTree.get id.b le = some (.Vint (ir B))) (hs : s < 64)
    (hQ : ∀ X' B' le', (bv64 X', B') = hstep (BitVec.ofInt 64 K) s (bv64 X, B) →
      PTree.get id.x le' = some (.Vlong X') → PTree.get id.b le' = some (.Vint (ir B')) →
      (∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le' = PTree.get y le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (cstep K s) Q empty_env le m := by
  wp_step; wp_step
  apply wp_if_eval
  rw [eval_hiZero hx]
  by_cases h0 : bv64 X &&& BitVec.ofInt 64 K = 0
  · simp (config := {decide := true}) only [h0, decide_true, Val.of_bool, Vtrue, typeof, cop, ite_true]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hb, typeof, cop, ir_add]
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gso _ _ (show id.x ≠ id.b by decide), hx, typeof, cop]
    have hw' : (bv32 Lib.Integers.Int64.iwordsize').toNat = 64 := by decide
    rw [if_pos (by simp only [bv32_ltu, hw', decide_eq_true_eq,
      toNat_ir (a := (s : Int)) (by omega) (by omega)]; omega)]
    refine hQ _ (B + s) _ ?_ (temps_gss _ _ _)
      (by rw [temps_gso _ _ (by decide), temps_gss]; push_cast; rfl) fun y h1 h2 => by
        rw [temps_gso _ _ h1, temps_gso _ _ h2]
    rw [bv64_shl, Nextelement.shift_amount (s : Int) (by omega) (by omega)]
    simp only [hstep, h0, ite_true]
    rfl
  · simp (config := {decide := true}) only [h0, decide_false, Val.of_bool, Vfalse, typeof, cop, ite_false]
    apply wp_skip
    exact hQ X B le (by simp only [hstep, h0, ite_false]) hx hb fun _ _ _ => rfl

/-- The first step, `if ((x & K32) == 0) { b = 32; x <<= 32; }`, from `b = 0`. -/
theorem wp_cstep0 {f : function} {Q : Post} {le : temp_env} {m : mem}
    {X : Lib.Integers.int64} (hx : PTree.get id.x le = some (.Vlong X))
    (hb : PTree.get id.b le = some (.Vint (ir 0)))
    (hQ : ∀ X' B' le', (bv64 X', B') = hstep K32 32 (bv64 X, 0) →
      PTree.get id.x le' = some (.Vlong X') → PTree.get id.b le' = some (.Vint (ir B')) →
      (∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le' = PTree.get y le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (sk (.Sifthenelse (hiZero 18446744069414584320)
      (.Ssequence (sk (.Sset id.b (ci 32 tint)))
        (sk (.Sset id.x (.Ebinop .Oshl (tul id.x) (ci 32 tint) tulong))))
      .Sskip)) Q empty_env le m := by
  wp_step; wp_step
  apply wp_if_eval
  rw [eval_hiZero hx]
  by_cases h0 : bv64 X &&& K32 = 0
  · simp (config := {decide := true}) only [h0, decide_true, Val.of_bool, Vtrue, typeof, cop, ite_true]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gso _ _ (show id.x ≠ id.b by decide), hx, typeof, cop]
    have hw' : (bv32 Lib.Integers.Int64.iwordsize').toNat = 64 := by decide
    rw [if_pos (by simp only [bv32_ltu, hw', decide_eq_true_eq,
      toNat_ir (a := (32 : Int)) (by omega) (by omega)]; omega)]
    refine hQ _ 32 _ ?_ (temps_gss _ _ _)
      (by rw [temps_gso _ _ (by decide), temps_gss]; rfl) fun y h1 h2 => by
        rw [temps_gso _ _ h1, temps_gso _ _ h2]
    rw [bv64_shl, Nextelement.shift_amount 32 (by omega) (by omega)]
    simp only [hstep, h0, ite_true]
    rfl
  · simp (config := {decide := true}) only [h0, decide_false, Val.of_bool, Vfalse, typeof, cop, ite_false]
    apply wp_skip
    exact hQ X 0 le (by simp only [hstep, h0, ite_false]) hx hb fun _ _ _ => rfl

/-- The last step, `if ((x & K1) == 0) b += 1;`. -/
theorem wp_cstepLast {f : function} {Q : Post} {le : temp_env} {m : mem}
    {X : Lib.Integers.int64} {B : Nat} (hx : PTree.get id.x le = some (.Vlong X))
    (hb : PTree.get id.b le = some (.Vint (ir B)))
    (hQ : ∀ le', PTree.get id.b le' = some (.Vint (ir (hstep K1 1 (bv64 X, B)).2)) →
      (∀ y, y ≠ id.b → PTree.get y le' = PTree.get y le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (sk (.Sifthenelse (hiZero 9223372036854775808)
      (sk (.Sset id.b (.Ebinop .Oadd (tv id.b) (ci 1 tint) tint))) .Sskip)) Q empty_env le m := by
  wp_step; wp_step
  apply wp_if_eval
  rw [eval_hiZero hx]
  by_cases h0 : bv64 X &&& K1 = 0
  · simp (config := {decide := true}) only [h0, decide_true, Val.of_bool, Vtrue, typeof, cop, ite_true]
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hb, typeof, cop, ir_add]
    refine hQ _ (by rw [temps_gss]; simp only [hstep, h0, ite_true]; push_cast; rfl)
      fun y h1 => by rw [temps_gso _ _ h1]
  · simp (config := {decide := true}) only [h0, decide_false, Val.of_bool, Vfalse, typeof, cop, ite_false]
    apply wp_skip
    exact hQ le (by simp only [hstep, h0, ite_false]; exact hb) fun _ _ => rfl

/-- `clz`: `b` becomes the first element of the nonzero word in `setwd`. -/
theorem wp_clz {f : function} {Q : Post} {le : temp_env} {m : mem} {Y : Lib.Integers.int64}
    (hY : PTree.get id.setwd le = some (.Vlong Y))
    (hQ : ∀ le', PTree.get id.b le' = some (.Vint (ir (clzOf (bv64 Y)))) →
      (∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le' = PTree.get y le) →
      Wp xi ge f rest Q empty_env le' m) :
    Wp xi ge f clz Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hY]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  let le0 := PTree.set id.b (.Vint (ir 0)) (PTree.set id.x (.Vlong Y) le)
  have ho0 : ∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le0 = PTree.get y le := fun y h1 h2 => by
    simp only [le0]; rw [temps_gso _ _ h2, temps_gso _ _ h1]
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_cstep0 (le := le0) (X := Y) (by simp only [le0]; rw [temps_gso _ _ (by decide), temps_gss])
    (temps_gss _ _ _) ?_
  intro X1 B1 le1 h1 hx1 hb1 ho1
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstep 18446462598732840960 16 hx1 hb1 (by decide) ?_
  intro X2 B2 le2 h2 hx2 hb2 ho2
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstep 18374686479671623680 8 hx2 hb2 (by decide) ?_
  intro X3 B3 le3 h3 hx3 hb3 ho3
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstep 17293822569102704640 4 hx3 hb3 (by decide) ?_
  intro X4 B4 le4 h4 hx4 hb4 ho4
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstep 13835058055282163712 2 hx4 hb4 (by decide) ?_
  intro X5 B5 le5 h5 hx5 hb5 ho5
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstepLast hx5 hb5 ?_
  intro le6 hb6 ho6
  apply hQ le6
  · rw [hb6]
    have : clzRun (bv64 Y) = hstep K1 1 (bv64 X5, B5) := by
      simp only [clzRun, K16, K8, K4, K2]; rw [← h1, ← h2, ← h3, ← h4, ← h5]
    rw [clzOf, this]
  · intro y hy1 hy2
    rw [ho6 y hy2, ho5 y hy1 hy2, ho4 y hy1 hy2, ho3 y hy1 hy2, ho2 y hy1 hy2, ho1 y hy1 hy2,
      ho0 y hy1 hy2]

end NautyVerified.Proofs.Isautom
