import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Count
import NautyVerified.Proofs.Nextelement.Satisfies

/-!
# `refine_sg_hits`, the outlined count phase

`refine_sg` calls the static `refine_sg_hits` for a nontrivial splitter cell.
Its body loads the work and mark arrays and the mark value into locals and runs
the count loop `wp_countLoop`, returning the number of touched cells.
`hits_satisfies`: `refine_sg_hits` satisfies `hitsSpec`. `wp_hitsCall`: the call
in `refine_sg` and the assignment of its result to `hitcells` compute the count
phase `countPhase`, as `wp_countLoop` did inline.
-/

namespace NautyVerified.Proofs.Sparse.Refine.Nontrivial

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse NautyVerified.Proofs.Sparse.Refine
open NautyVerified.Proofs.Set (sk pv)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph CountScan)
open Hex.GraphIso.Nauty (IsCell)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls}

/-- The arguments of `refine_sg_hits`. -/
def hitsArgs (L : Loc) (n split : Nat) : List val :=
  [.Vptr L.bl L.lofs, .Vptr L.bp L.pofs, .Vint (ir L.level), .Vint (ir n), .Vptr L.bv L.vo,
   .Vptr L.bd L.dofs, .Vptr L.be L.eo, .Vint (ir split)]

/-- `refine_sg_hits`'s specification: the count phase of the splitter cell at
`split`, returning the number of touched cells. -/
def hitsSpec {n : Nat} (L : Loc) (G : Hex.SparseGraph n) (s : RefineSt n) (S : Scr)
    (split len : Nat) : FunSpec where
  pre args m := args = hitsArgs L n split ∧ Ok n L ∧ Mem m L G s S ∧ Rep L s S ∧
    s.Valid L.level ∧ CRep s S (s.marks, s.hits, #[]) ∧ IsCell s.ptn L.level split len ∧
    split + len ≤ n
  post _ m t v m' := t = E0 ∧ v = .Vint (ir (countPhase (.ofGraph G) s split).2.2.size) ∧
    ∃ S', Mem m' L G s S' ∧ Rep L s S' ∧ S'.st1 = S.st1 ∧
      CRep s S' (countPhase (.ofGraph G) s split) ∧
      CountScan n s.stamp s.marks (countPhase (.ofGraph G) s split).1
        (countPhase (.ofGraph G) s split).2.2 s.cellstart (countPhase (.ofGraph G) s split).2.1
        (seenTo (.ofGraph G) s split (split + len) 0) ∧
      Frame L m m'

/-- `refine_sg_hits`'s temporaries on entry. -/
def hitsEntry (L : Loc) (n split : Nat) : temp_env :=
  PTree.set id.isplit (.Vint (ir split)) (PTree.set id.e (.Vptr L.be L.eo)
    (PTree.set id.d (.Vptr L.bd L.dofs) (PTree.set id.v (.Vptr L.bv L.vo)
      (PTree.set id.n (.Vint (ir n)) (PTree.set id.level (.Vint (ir L.level))
        (PTree.set id.ptn (.Vptr L.bp L.pofs) (PTree.set id.lab (.Vptr L.bl L.lofs)
          (create_undef_temps sparse.fn.«nausparse:refine_sg_hits».fn_temps))))))))

theorem hits_satisfies {n : Nat} (L : Loc) (G : Hex.SparseGraph n) (s : RefineSt n) (S : Scr)
    (split len : Nat) :
    Satisfies xi sge (.Internal sparse.fn.«nausparse:refine_sg_hits») (hitsSpec L G s S split len) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = hitsEntry L n split ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, hitsEntry L n split, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hok, hm, hr, hv, hcr, hcc, hb⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [sparse.fn.«nausparse:refine_sg_hits».fn_body_eq, hits_body_eq]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_w1 hok hm]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_w3 hok hm]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_w4 hok hm]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_vmark1 (hm.k1.dyn.ptr (Trivial.mc1_pos hok))]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Callee.eval_mvInit hm]
    let le1 := PTree.set id.«mv» (.Vint (ir S.st1)) (PTree.set id.«vm» (.Vptr L.mb1 Ptrofs.zero)
      (PTree.set id.«hcl» (.Vptr L.b4 Ptrofs.zero) (PTree.set id.«hts» (.Vptr L.b3 Ptrofs.zero)
        (PTree.set id.«cst» (.Vptr L.b1 Ptrofs.zero)
          (PTree.set id.«hitcells» (.Vint (ir 0)) (hitsEntry L n split))))))
    have ht : Callee.HT le1 L n S.st1 := by constructor <;> rfl
    apply wp_seq; simp only [seqPost, Post.after]
    refine wp_countLoop (split := split) (len := len) hok hm hr ht hv hcr hcc hb rfl rfl ?_
    intro le2 m2 S2 hm2 hr2 hs2 hcr2 hsc2 hf2 hhc2 _
    wp_step; wp_step
    apply wp_return_some_eval
    simp only [Exec.evalExpr, hhc2, typeof, cop, sparse.fn.«nausparse:refine_sg_hits».fn_return_eq,
      Isautom.free_empty]
    exact ⟨by simp, rfl, S2, hm2, hr2, hs2, hcr2, hsc2, hf2⟩

/-! ## The call in `refine_sg` -/

theorem type_hits :
    type_of_fundef (.Internal sparse.fn.«nausparse:refine_sg_hits») =
      .Tfunction [tptr tint, tptr tint, tint, tint, tptr tulong, tptr tint, tptr tint, tint] tint
        Common.AST.cc_default := rfl

/-- The call `hitcells = refine_sg_hits(lab, ptn, level, n, v, d, e, isplit);`. -/
theorem wp_hitsCall {n : Nat} {L : Loc} {G : Hex.SparseGraph n} {S : Scr} {Q : Post}
    {le : temp_env} {m : mem} {s : RefineSt n} {split len : Nat}
    (hok : Ok n L) (hm : Mem m L G s S) (hr : Rep L s S) (ht : Tmp le L s) (hv : s.Valid L.level)
    (hcr : CRep s S (s.marks, s.hits, #[]))
    (hc : IsCell s.ptn L.level split len) (hb : split + len ≤ n)
    (hi : PTree.get id.«isplit» le = some (.Vint (ir split)))
    (hQ : ∀ le' m' S', Mem m' L G s S' → Rep L s S' → S'.st1 = S.st1 →
      CRep s S' (countPhase (.ofGraph G) s split) →
      CountScan n s.stamp s.marks (countPhase (.ofGraph G) s split).1
        (countPhase (.ofGraph G) s split).2.2 s.cellstart (countPhase (.ofGraph G) s split).2.1
        (seenTo (.ofGraph G) s split (split + len) 0) →
      Frame L m m' →
      PTree.get id.«hitcells» le' = some (.Vint (ir (countPhase (.ofGraph G) s split).2.2.size)) →
      (∀ x, x ∉ [id.«hitcells», idOf 749] → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge F hitsCall Q empty_env le m := by
  wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.hits Ptrofs.zero)
    (targs := [tptr tint, tptr tint, tint, tint, tptr tulong, tptr tint, tptr tint, tint])
    (tres := tint) (cc := Common.AST.cc_default) _ (hitsSpec L G s S split len)
    (hits_satisfies L G s S split len) rfl ?_ ?_ ?_ type_hits
    ⟨rfl, hok, hm, hr, hv, hcr, hc, hb⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get id.«nausparse:refine_sg_hits» (empty_env : env) = none from rfl,
      find_hits, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, ht.lab, ht.ptn, ht.level, ht.n, ht.v, ht.d, ht.e,
      hi, typeof, cop, hitsArgs]
  · simp [Genv.find_funct, funct_hits]
  rintro t v m' ⟨rfl, rfl, S', hm', hr', hs', hcr', hsc', hf'⟩
  simp only [set_opttemp, E0_append]
  wp_step
  simp only [temps_gss, cop]
  refine hQ _ m' S' hm' hr' hs' hcr' hsc' hf' (temps_gss _ _ _) fun x hx => ?_
  rw [temps_gso _ _ (fun h => hx (by simp [h])), temps_gso _ _ (fun h => hx (by simp [h]))]

end NautyVerified.Proofs.Sparse.Refine.Nontrivial
