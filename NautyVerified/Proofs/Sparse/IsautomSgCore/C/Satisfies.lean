import NautyVerified.Proofs.Sparse.IsautomSgCore.C.Entry

/-!
# `isautom_sg_core` satisfies its specification

`isautomSgCore_body`: from the entry state of `pre_entry`'s `Start`, the body loads the
struct's fields, runs the loop over the vertices (`wp_main`), stores `val` back and returns
the result, certifying the call.

`isautomSgCore_satisfies`: the Clight function satisfies `IsautomSgCore.funSpec`.
-/

namespace NautyVerified.Proofs.IsautomSgCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.IsautomSgCore (Par St)
open NautyVerified.Proofs.RefineCells (fofs fofs_unsigned toMem)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The temporaries on entry. -/
def entryTemps (C : Ctx) : temp_env :=
  PTree.set sparse.id.«a» (.Vptr C.bs Ptrofs.zero) (create_undef_temps F.fn_temps)

set_option hygiene false in
/-- One field load `X = a->X;`. -/
macro "iasgFld" lf:ident ld:term : tactic => `(tactic| (
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_set_eval
  rw [eval_fld (b := C.bs) (by simp (disch := decide) only [temps_gso, temps_gss]) ($lf _) rfl $ld]
  simp only [E0_append]))

set_option maxHeartbeats 2000000 in
theorem isautomSgCore_body {Q : Post} {C : Ctx} {s : St} (hS : Start C s)
    (hQ : ∀ v m', (∀ g, Sparse.IsautomSgCore.Cert g [.Vptr C.bs Ptrofs.zero] C.m0 v m') →
      Q.ret E0 v m') :
    Wp xi sge F body Q empty_env (entryTemps C) C.m0 := by
  simp only [body, entryTemps]
  iasgFld lf_v hS.f_v
  iasgFld lf_d hS.f_d
  iasgFld lf_e hS.f_e
  iasgFld lf_p hS.f_p
  iasgFld lf_mark hS.f_mark
  iasgFld lf_marksz hS.f_marksz
  iasgFld lf_digraph hS.f_digraph
  iasgFld lf_n hS.f_n
  iasgFld lf_val hS.f_val
  refine wp_main ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hS.memOk hS.dims hS.val
    (by simp (disch := decide) only [temps_gso, temps_gss]) ?_
  all_goals try simp (disch := decide) only [temps_gso, temps_gss]
  intro b s' hl m' hM' hb
  apply hQ
  intro g
  have := hS.cert g m'
  rw [hl] at this
  exact this hM' hb

/-! ## The function -/

open CompCert4Lean.Lib.Coqlib in
theorem norepet_of_nodup {A : Type} : ∀ {l : List A}, l.Nodup → list_norepet l
  | [], _ => .nil _
  | _ :: _, h => .cons _ (List.nodup_cons.1 h).1 (norepet_of_nodup (List.nodup_cons.1 h).2)

open CompCert4Lean.Lib.Coqlib in
theorem disjoint_of {A : Type} {l1 l2 : List A} (h : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) :
    list_disjoint l1 l2 := fun x y hx hy => h x hx y hy

theorem isautomSgCore_satisfies :
    Satisfies xi sge (.Internal sparse.fn.isautom_sg_core) (Sparse.IsautomSgCore.funSpec sge) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ C s, args = [.Vptr C.bs Ptrofs.zero] ∧ C.m0 = m₀ ∧ Start C s ∧
      e = empty_env ∧ le = entryTemps C ∧ m = m₀) ?_ ?_ (record := ?_)
  · rintro args m hp
    obtain ⟨C, s, rfl, hm, hS⟩ := pre_entry hp
    refine ⟨empty_env, entryTemps C, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, C, s, rfl, hm, hS, rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup (by decide)
    · exact disjoint_of (by decide)
  · rintro args m₀ -
    rw [triple_iff_wp]
    rintro e le m ⟨C, s, rfl, rfl, hS, rfl, rfl, rfl⟩
    rw [sparse.fn.isautom_sg_core.fn_body_eq, body_eq]
    exact isautomSgCore_body hS fun v m' hc => ⟨rfl, hc _⟩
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
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact hpost
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

end NautyVerified.Proofs.IsautomSgCore
