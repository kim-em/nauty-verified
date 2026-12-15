import NautyVerified.Proofs.IO.WriteLink

/-!
# `nv_put_ints` with no entries

`nv_put_ints(pos, p, 0)` returns `pos` after doing nothing, whatever the pointer
value `p` (the loop never reads it): `putIntsNilSpecB`. `sparse_main` makes
this call as `nv_put_ints(op, canong.e + canong.v[i], canong.d[i])`, and when
the canonical graph has no edges, `canong.e` is `NULL`.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Proofs.IO.PutAux

theorem put_ints_nil_satisfies {ge : genv} {ob : ident} (I : PutCore.Ids) {f : function}
    (hbody : f.fn_body = PutCore.intsBody I)
    (hparams : f.fn_params = [(PI.pos, tint), (PI.a, tptr tint), (PI.n, tlong)])
    (hvars : f.fn_vars = []) (hret : f.fn_return = tint)
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [PI.pos, PI.a, PI.n] (var_names f.fn_temps))
    (hne : f ≠ Source.dense.fn.nextelement) (hrec : Unrecorded f) (P : List Nat) (p : Common.Values.val) :
    Satisfies Statement.xi ge (.Internal f) (putIntsNilSpecB ob P p) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m => e = empty_env ∧
    le = PTree.set PI.n (.Vlong (lr 0)) (PTree.set PI.a p
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps))) ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]
      exact .cons _ (fun h => by simp at h; rcases h with h | h <;> exact absurd h (by decide))
        (.cons _ (fun h => by simp at h; exact absurd h (by decide)) (.cons _ (fun h => by cases h) (.nil _)))
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ ⟨rfl, hP, -⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [hbody]
    have hn : PTree.get PI.n (PTree.set PI.n (.Vlong (lr 0)) (PTree.set PI.a p
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps)))) =
        some (.Vlong (lr 0)) := temps_gss _ _ _
    generalize hle : PTree.set PI.n (.Vlong (lr 0)) (PTree.set PI.a p
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps))) = le0 at hn ⊢
    have hpos0 : PTree.get PI.pos le0 = some (.Vint (ir P.length)) := by
      rw [← hle, temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cast_i_l, cast_int_long_ir (show InInt 0 by unfold InInt; omega),
      after_E0]
    apply wp_seq; simp only [seqPost]
    let I := fun (_ : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
      m' = m ∧ t = E0 ∧ PTree.get PI.j le' = some (.Vlong (lr 0)) ∧
        PTree.get PI.n le' = some (.Vlong (lr 0)) ∧
        PTree.get PI.pos le' = some (.Vint (ir P.length))
    let J := fun (_ : Nat) (_ : trace) (_ : env) (_ : temp_env) (_ : mem) => False
    refine wp_loop (I := I) (J := J) (n := 0) ?_ ?_
      ⟨rfl, rfl, rfl, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn,
        by rw [temps_gso _ _ (by decide)]; exact hpos0⟩
    · rintro r t e' le' m' ⟨rfl, rfl, rfl, hj, hn', hpos'⟩
      unfold PutCore.step
      apply wp_seq; simp only [seqPost]
      apply wp_seq; simp only [seqPost]
      apply wp_skip
      apply wp_if_eval
      simp only [Exec.evalExpr, hj, hn', typeof, lt_ll',
        lt_lr (a := 0) (b := 0) (by omega) (by omega) (by omega) (by omega),
        Exec.bool_of_bool]
      simp only [show ¬ (0 : Int) < 0 by omega, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      apply wp_break
      simp only [Post.after, append_E0]
      apply wp_seq; simp only [seqPost]
      apply wp_skip
      apply wp_return_some_eval
      simp only [Exec.evalExpr, hpos', typeof, hret, cast_ii', after_after, after_E0]
      show match Mem.free_list _ [] with | some m' => _ | none => False
      simp only [Mem.free_list, Post.after, append_E0]
      exact ⟨rfl, P, hP, rfl, Appends.nil ob P⟩
    · rintro r t e' le' m' ⟨⟩

theorem sparse_put_ints_nil_satisfies (P : List Nat) (p : Common.Values.val) :
    Satisfies Statement.xi (globalenv sparse.locals) (.Internal sparse.fn.nv_put_ints)
      (putIntsNilSpecB sparse.id.nv_outbuf P p) :=
  put_ints_nil_satisfies (ob := sparse.id.nv_outbuf) PutCore.sparseIds
    (sparse.fn.nv_put_ints.fn_body_eq.trans PutCore.sparse_ints_body) rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) P p

end NautyVerified.Proofs.IO
