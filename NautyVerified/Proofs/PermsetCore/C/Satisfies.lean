import NautyVerified.Proofs.PermsetCore.C.Entry
import NautyVerified.Proofs.Refine.TrivFoot

/-!
# `permset_core` satisfies its specification

`permsetCore_satisfies`: the C function `permset_core` satisfies `PermsetCore.funSpec`. From
`pre_start`'s `Start`, the body zeroes `set2` (`wp_zeros`), runs the words of `set1`
(`wp_words`, following the model's `words`) and returns `0`. The exit memory differs from the
entry memory only inside `set2`, which holds plain bytes: `set2`'s words, the model's final
contents. So the footprint call's semantics yields the same result (`sem_of_agrees`),
certifying the call (`PermsetCore.Cert`).
-/

namespace NautyVerified.Proofs.PermsetCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Hybrid.Footprint
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.RefineCells (RO base W64)
open NautyVerified.RefineCells (byteNat natByte wordAt intAt)
open NautyVerified.PermsetCore (Par Dom)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The temporaries on entry. -/
def entryTemps {args : List val} {m : mem} (S : Start args m) : temp_env :=
  PTree.set id.perm (.Vptr S.bp S.op) (PTree.set id.n (.Vint S.nn) (PTree.set id.m (.Vint S.mm)
    (PTree.set id.set2 (.Vptr S.b2 S.o2) (PTree.set id.set1 (.Vptr S.b1 S.o1)
      (create_undef_temps Source.dense.fn.permset_core.fn_temps)))))

theorem bv64_zero : bv64 Int64.zero = 0#64 := by decide

/-- `Start`'s regions are pairwise apart: distinct blocks. -/
theorem Start.disjoint {args : List val} {m : mem} (S : Start args m) :
    Disjoint (psLocs S.b1 S.o1 S.b2 S.o2 S.bp S.op S.P.m S.P.n) := by
  obtain ⟨d12, d1p, d2p⟩ := S.distinct
  simp only [Disjoint, psLocs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, Apart]
  exact ⟨⟨.inl d12, .inl d1p⟩, .inl d2p, fun _ h => h.elim⟩

/-- The certificate from the exit memory: it agrees with the entry memory outside `set2`, and
`set2` holds plain bytes, the words of `sF`. -/
theorem Start.cert {args : List val} {m : mem} (S : Start args m) (g : Senv.t) {m' : mem}
    (hag : Agrees m [loc2 S.b2 S.o2 S.P.m] m')
    (hc : Mem.loadbytes m' S.b2 (Ptrofs.unsigned S.o2) (ZArith.BinInt.Z.of_nat (8 * S.P.m)) =
      some (((RefineCells.words S.sF S.P.m).map natByte).map memval.Byte)) :
    PermsetCore.Cert g args m (.Vlong (lr 0)) m' := by
  have hargs := S.args_eq
  refine sem_of_agrees (S := PermsetCore.spec) (ptrs := []) ?_ ?_ S.located ?_ S.read S.ran rfl ?_
    (hag.widen ?_) ?_
  · intro a ha
    rw [hargs] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial
  · rfl
  · exact S.disjoint
  · intro p hp hw
    simp only [psLocs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · cases hw
    · exact ⟨by simp [RefineCells.length_words], S.wr2⟩
    · cases hw
  · rintro b z ⟨l, hl, hrest⟩
    simp only [loc2, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    exact ⟨_, by simp [psLocs], hrest⟩
  · intro p hp hw
    simp only [psLocs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · cases hw
    · exact hc
    · cases hw

set_option maxHeartbeats 1000000 in
theorem permsetCore_body {args : List val} {m : mem} (S : Start args m) {Q : Post}
    (hQ : ∀ m' (ws' : Nat → Lib.Integers.int64), (∀ g, PermsetCore.Cert g args m (.Vlong (lr 0)) m') →
      ArrayAt m' .Mint64 S.b2 (base S.o2) (longs ws') S.P.m → Unch m m' (· = S.b2) →
      Agrees m [loc2 S.b2 S.o2 S.P.m] m' → (fun j => bv64 (ws' j)) = S.sF →
      Q.ret E0 (.Vlong (lr 0)) m') :
    Wp xi ge Source.dense.fn.permset_core body Q empty_env (entryTemps S) m := by
  have hdom := S.dom
  have hM : S.P.m < 2147483648 := by have := hdom.m_lt; omega
  obtain ⟨d12, d1p, d2p⟩ := S.distinct
  simp only [body]
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_zeros S.a2 hM (by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss])
    (by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, S.mm_eq]) ?_
  intro le1 m1 hk1 hA1 hP1 hU1 hAg1
  have hf0 : Frame m (entryTemps S) S.P S.b1 S.o1 S.b2 S.o2 S.bp S.op :=
    { h1 := by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
      h2 := by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
      hm := by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, S.mm_eq]
      hperm := by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
      s1 := S.s1, pfit := S.pfit, pl := S.pl, dom := hdom, d12 := d12, dp2 := d2p.symm }
  have hf1 := (hf0.unch hU1).temps hk1
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_words hf1 hA1 (sF := S.sF) ?_ ?_
  · have hr := S.run
    simp only [NautyVerified.PermsetCore.run, if_pos hdom] at hr
    simpa only [bv64_zero] using hr
  intro le2 m2 ws' hk2 hA2 hU2 hAg2 hws
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_return_some_eval
  simp only [Exec.evalExpr, typeof, Source.dense.fn.permset_core.fn_return_eq,
    show blocks_of_env ge empty_env = [] from rfl, Mem.free_list, E0_append]
  refine hQ m2 ws' (fun g => S.cert g (hAg1.trans hAg2.1) ?_) hA2 (hU1.trans hU2)
    (hAg1.trans hAg2.1) hws
  exact Proofs.Refine.act_after hA2 (Proofs.Refine.PlainAt.agreesB hP1 hAg2)
    (fun k _ => congrFun hws k)

theorem bind_entry {args : List val} {m : mem} (S : Start args m) :
    bind_parameter_temps Source.dense.fn.permset_core.fn_params args
      (create_undef_temps Source.dense.fn.permset_core.fn_temps) = some (entryTemps S) := by
  cases S; subst_vars; rfl

open CompCert4Lean.Lib.Coqlib in
theorem norepet_of_nodup {A : Type} : ∀ {l : List A}, l.Nodup → list_norepet l
  | [], _ => .nil _
  | _ :: _, h => .cons _ (List.nodup_cons.1 h).1 (norepet_of_nodup (List.nodup_cons.1 h).2)

open CompCert4Lean.Lib.Coqlib in
theorem disjoint_of {A : Type} {l1 l2 : List A} (h : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) :
    list_disjoint l1 l2 := fun x y hx hy => h x hx y hy

/-- `permset_core` satisfies its specification. -/
theorem permsetCore_satisfies :
    Satisfies xi ge (.Internal Source.dense.fn.permset_core) (PermsetCore.funSpec ge) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ S : Start args m₀, e = empty_env ∧ le = entryTemps S ∧ m = m₀) ?_ ?_ (record := ?_)
  · rintro args m hp
    obtain ⟨S⟩ := pre_start hp
    refine ⟨empty_env, entryTemps S, m, ⟨?_, ?_, ?_, .nil _ _, ?_⟩, S, rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup (by decide)
    · exact disjoint_of (by decide)
    · exact bind_entry S
  · rintro args m₀ -
    rw [triple_iff_wp]
    rintro e le m ⟨S, rfl, rfl, rfl⟩
    rw [Source.dense.fn.permset_core.fn_body_eq, body_eq]
    exact permsetCore_body S fun m' _ hc _ _ _ _ => ⟨rfl, hc _⟩
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact hpost
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

end NautyVerified.Proofs.PermsetCore
