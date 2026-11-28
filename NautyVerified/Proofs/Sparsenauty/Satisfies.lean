import NautyVerified.Proofs.Sparsenauty.Scan
import NautyVerified.Proofs.Sparsenauty.TopInit
import NautyVerified.Proofs.Alloc.DynG

/-!
# `sparsenauty` satisfies `sparsenautySpec`

`sparsenauty_satisfies`: given `nauty` against `nautySpecG` at `sparseRep`
(for any search policy, whose final state agrees with `runColored G` on the
fields `sparse_main` writes, `SameResult`), nausparse.c's `sparsenauty`
satisfies the harness's `sparsenautySpec`: `options->dispatch` is
`&dispatch_sparse`; the loop search over the rows finds none
(`wp_scanLoop`), so `options->digraph` stays 0; the workspace `snwork` is
(re)allocated for `2 * 500 * m` setwords; `nauty` runs; `options->digraph` is
written back. The statics `nautySpecG` asks for at the call are those of the
initial memory (`topInit_sparse`, `statics_init`), carried across the
allocation.
-/

namespace NautyVerified.Proofs.Sparsenauty

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search (FieldAt hexNodeG)
open NautyVerified.Proofs.Alloc (DynAt)
open NautyVerified.Proofs.Sparse (SparseGraphAt sge)
open NautyVerified.Proofs.Dispatch (sparseRep sparseOps sparseGraphRep sparseCanonPre Arrs)
open NautyVerified.Proofs.Top (OptionsAtG nullArg nautySpecG rootG)
open Hex.GraphIso Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

attribute [local instance] NautyEnv.sparse Top.TopEnv.sparse

/-- The temporaries on entry. -/
def snTemps (bg bl bp bo bst bc : block) : temp_env :=
  PTree.set sparse.id.h (.Vptr bc Ptrofs.zero) (PTree.set sparse.id.stats (.Vptr bst Ptrofs.zero)
    (PTree.set sparse.id.options (.Vptr Block.options Ptrofs.zero)
      (PTree.set sparse.id.orbits (.Vptr bo Ptrofs.zero) (PTree.set sparse.id.ptn (.Vptr bp Ptrofs.zero)
        (PTree.set sparse.id.lab (.Vptr bl Ptrofs.zero) (PTree.set sparse.id.sg (.Vptr bg Ptrofs.zero)
          (create_undef_temps sparse.fn.sparsenauty.fn_temps)))))))

theorem SgInit.unch {m m' : mem} {S : block → Prop} {bc : block} {cofs : ptrofs}
    (h : Sparse.Init.SgInit m bc cofs) (hu : Unch m m' S) (hb : ¬ S bc) : Sparse.Init.SgInit m' bc cofs where
  ndeW := hu.access _ _ _ _ hb h.ndeW
  nvW := hu.access _ _ _ _ hb h.nvW
  w := by rw [hu.load _ _ _ hb]; exact h.w
  v := by rw [hu.load _ _ _ hb]; exact h.v
  d := by rw [hu.load _ _ _ hb]; exact h.d
  e := by rw [hu.load _ _ _ hb]; exact h.e
  vW := hu.access _ _ _ _ hb h.vW
  dW := hu.access _ _ _ _ hb h.dW
  eW := hu.access _ _ _ _ hb h.eW
  vlen := by rw [hu.load _ _ _ hb]; exact h.vlen
  dlen := by rw [hu.load _ _ _ hb]; exact h.dlen
  elen := by rw [hu.load _ _ _ hb]; exact h.elen
  vlenW := hu.access _ _ _ _ hb h.vlenW
  dlenW := hu.access _ _ _ _ hb h.dlenW
  elenW := hu.access _ _ _ _ hb h.elenW

/-- A permission at the start of a block outside the changed ones survives. -/
theorem perm0_unch {m m' : mem} {S : block → Prop} {b : block}
    (h : Mem.perm m b (zOfInt 0) .Cur .Nonempty) (hu : Unch m m' S) (hb : ¬ S b) :
    Mem.perm m' b (zOfInt 0) .Cur .Nonempty := by
  have hr : Mem.range_perm m b (zOfInt 0) (zOfInt 1) .Cur .Nonempty := fun o ho => by
    have h1 : intOfZ (zOfInt 0) ≤ intOfZ o := ho.1
    have h2 : intOfZ o < intOfZ (zOfInt 1) := ho.2
    simp only [intOfZ_zOfInt] at h1 h2
    rw [show o = zOfInt 0 by apply intOfZ_injective; rw [intOfZ_zOfInt]; omega]
    exact h
  exact Top.range_perm_unch hr hu hb (zOfInt 0) ⟨Int.le_refl _, by
    change intOfZ (zOfInt 0) < intOfZ (zOfInt 1); simp [intOfZ_zOfInt]⟩

kernel_rfl fld_nv : ∀ (b : block) (o : ptrofs),
  Exec.lvalOfField sparseGe Sparse.sgTy sparse.id.nv (.Vptr b o) =
    some (b, Ptrofs.add o (Ptrofs.repr (zOfInt 16)), .Full)

/-- `options->fld`, as nausparse.c's Clight writes it. -/
abbrev sOptF (fld : ident) (ty : Cfrontend.Ctypes.type) : expr :=
  .Efield (.Ederef (.Etempvar sparse.id.options (tptr (.Tstruct sparse.id.optionstruct noattr)))
    (.Tstruct sparse.id.optionstruct noattr)) fld ty

theorem eval_sOptF {e : env} {le : temp_env} {m : mem} {fld : ident} {ty : Cfrontend.Ctypes.type}
    {chunk : memory_chunk} {off : Int} {v : val}
    (hle : PTree.get sparse.id.options le = some (.Vptr Block.options Ptrofs.zero))
    (hfld : ∀ l o, Exec.lvalOfField sparseGe (.Tstruct dense.id.optionstruct noattr) fld (.Vptr l o) =
      some (l, Ptrofs.add o (Ptrofs.repr (zOfInt off)), .Full))
    (hacc : Cfrontend.Ctypes.access_mode ty = .By_value chunk) (h0 : 0 ≤ off) (h1 : off < 2 ^ 64)
    (hf : FieldAt m chunk Block.options off v) :
    Exec.evalExpr sparseGe e le m (sOptF fld ty) = some v :=
  Top.eval_optFG hle hfld hacc h0 h1 hf

variable {xi : ExternalCalls}

/-- `nautySpecG` at `sparseRep` for the sparse harness, its postcondition
adding that the canonical store's blocks are not the options block (they are
`canong` and the arrays `init_sg` allocates). `sparsenauty` writes
`options->digraph` after `nauty` returns, and `sparse_main` reads the store
afterwards, so it needs this separation, which `nautySpecG`'s postcondition
does not state. -/
def nautySpecS {n k : Nat} (G : Sparse.Colored n k)
    [P : Generic.Policy (Nauty.Sparse.State n) n (γ := Nauty.Sparse.Graph n)]
    (c0 : Nauty.Sparse.Storage n) (gens : List (Array Nat)) (gl : Arrs) (bg bl bp bo bst bc : block)
    (capD : Nat) (bD : block) : FunSpec where
  pre := (nautySpecG sparseRep (graphOf G) gl (partOf G).1 (partOf G).2 c0 gens (Harness.wordsOf n)
    Block.options Block.dummyfile Block.emitGenerator Block.dispatchSparse bg bl bp bo bst bc capD bD).pre
  post args m t v m' :=
    (nautySpecG sparseRep (graphOf G) gl (partOf G).1 (partOf G).2 c0 gens (Harness.wordsOf n)
      Block.options Block.dummyfile Block.emitGenerator Block.dispatchSparse bg bl bp bo bst bc capD
      bD).post args m t v m' ∧
    let r := hexNodeG (O := sparseOps) true (graphOf G) 1 (partOf G).2.length
      (rootG (partOf G).1 (partOf G).2 c0)
    ∃ cl, sparseRep.CanonRep m' cl bc Ptrofs.zero (Harness.wordsOf n)
      (Nauty.Sparse.updatecan (graphOf G) r.2.canong.toRows r.2.canonlab r.2.samerows) n ∧
      ∀ z ∈ sparseRep.canonBlocks cl bc, z ≠ Block.options

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem sparsenauty_satisfies {n k : Nat} (G : Sparse.Colored n k)
    [P : Generic.Policy (Nauty.Sparse.State n) n (γ := Nauty.Sparse.Graph n)]
    (c0 : Nauty.Sparse.Storage n) (gens : List (Array Nat)) (gl : Arrs) (bg bl bp bo bst bc : block)
    (hrs : SameResult G (hexNodeG (O := sparseOps) true (graphOf G) 1 (partOf G).2.length
      (rootG (partOf G).1 (partOf G).2 c0)).2)
    (hN : ∀ capD bD, Satisfies xi sparseGe (.Internal dense.fn.nauty)
      (nautySpecS G c0 gens gl bg bl bp bo bst bc capD bD)) :
    Satisfies xi sparseGe (.Internal sparse.fn.sparsenauty) (sparsenautySpec G gens gl bg bl bp bo bst bc) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = snTemps bg bl bp bo bst bc ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, snTemps bg bl bp bo bst bc, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀' ⟨rfl, hinit, hopt, hgr, hgok, hlab, hptn, hob, hcpre, hbcp, hst, hpw, hn0, hnmax⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, hmm⟩
    subst hmm
    rw [sparse.fn.sparsenauty.fn_body_eq, body_eq]
    simp only [body]
    obtain ⟨m₀, hm0, hu0, hgrow, hfresh⟩ := hinit
    obtain ⟨H, hHG, hsg, hrd⟩ := hgr
    have hdsv : Mem.valid_block m₀ Block.dispatchSparse := valid_init hm0 (by decide)
    have hvp : Mem.valid_pointer m Block.dispatchSparse (zOfInt 0) = true :=
      dispatchSparse_vp hm0 hu0 (by rintro (h | h); exact absurd h (by decide); exact h hdsv)
    have hopts : PTree.get sparse.id.options (snTemps bg bl bp bo bst bc) =
        some (.Vptr Block.options Ptrofs.zero) := by
      simp (config := {decide := true}) only [snTemps, temps_gso, temps_gss]
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [Exec.evalExpr, show Exec.evalExpr sparseGe empty_env _ m (sOptF sparse.id.dispatch
      (tptr (Tstruct sparse.id._1027 noattr))) = _ from eval_sOptF hopts Top.SparseTop.field_oDispatch rfl
      (by decide) (by decide) hopt.dispatch]
    simp only [Exec.evalExpr, Exec.evalLvalue, Exec.lvalOfVar,
      show PTree.get sparse.id.dispatch_sparse (empty_env : env) = none from rfl,
      find_dispatchSparse, typeof]
    rw [Top.ne_same_ptr _ _ _ _ _ hvp]
    simp only [cop, Val.of_bool, Bool.false_eq_true, ite_false]
    apply wp_skip
    simp only [seqPost, Post.after, E0_append]
    have hsgT : PTree.get sparse.id.sg (snTemps bg bl bp bo bst bc) = some (.Vptr bg Ptrofs.zero) := by
      simp (config := {decide := true}) only [snTemps, temps_gso, temps_gss]
    have hnl : n < 1073741824 := by omega
    -- n = sg->nv
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [show Exec.evalExpr sparseGe empty_env (snTemps bg bl bp bo bst bc) m
        (.Efield (.Ederef (.Etempvar sparse.id.sg (tptr Sparse.sgTy)) Sparse.sgTy) sparse.id.nv tint) =
        some (.Vint (ir n)) by
      simp only [Exec.evalExpr, hsgT, typeof, Exec.derefLoc,
        show Cfrontend.Ctypes.access_mode Sparse.sgTy = .By_copy from rfl, fld_nv,
        Cfrontend.Ctypes.access_mode, Mem.loadv]
      exact hsg.nv]
    simp only [seqPost, Post.after, E0_append]
    -- m = SETWORDSNEEDED(n)
    let le0 := PTree.set sparse.id.n (.Vint (ir n)) (snTemps bg bl bp bo bst bc)
    have hn : PTree.get sparse.id.n le0 = some (.Vint (ir (n : Int))) := temps_gss _ _ _
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [show Exec.evalExpr sparseGe empty_env le0 m
      (.Ebinop .Oadd (.Ebinop .Oshr (.Ebinop .Osub (Refine.tv sparse.id.n) (ci 1 tint) tint) (ci 6 tint) tint)
        (ci 1 tint) tint) = some (.Vint (ir (Harness.wordsOf n : Int))) by
      simp only [Exec.evalExpr, hn, Refine.tv, typeof, cop]
      rw [show Lib.Integers.Int.repr (zOfInt 1) = ir 1 from rfl,
        show Lib.Integers.Int.repr (zOfInt 6) = ir 6 from rfl,
        show Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true from rfl, ite_eq_left (rfl : true = true), ir_sub,
        ir_shr6 ⟨by omega, by omega⟩]
      simp only [cop, ir_add]
      congr 3
      simp only [Harness.wordsOf, Statement.setwordsNeeded]
      omega]
    simp only [seqPost, Post.after, E0_append]
    let le1 := PTree.set sparse.id.m (.Vint (ir (Harness.wordsOf n : Int))) le0
    have hT1 : ∀ x, x ≠ sparse.id.m → x ≠ sparse.id.n →
        PTree.get x le1 = PTree.get x (snTemps bg bl bp bo bst bc) := fun x h1 h2 => by
      rw [temps_gso _ _ h1, temps_gso _ _ h2]
    -- digraph = options->digraph
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_sOptF (fld := sparse.id.digraph) (ty := tint) (by rw [hT1 _ (by decide) (by decide)]; exact hopts) Top.SparseTop.field_oDigraph rfl
      (by decide) (by decide) hopt.digraph]
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, Refine.tv, typeof, cop]
    rw [ite_eq_left (by decide)]
    -- SG_VDE
    wp_step
    refine Sparse.Init.wp_once ?_
    let le2 := PTree.set sparse.id.digraph (.Vint (ir 0)) le1
    have hsg2 : PTree.get sparse.id.sg le2 = some (.Vptr bg Ptrofs.zero) := by
      rw [temps_gso _ _ (by decide), hT1 _ (by decide) (by decide)]; exact hsgT
    have hfield : ∀ (le' : temp_env) (f : ident) (ty : Cfrontend.Ctypes.type) (chunk : memory_chunk) (k : Int)
        (x : val), PTree.get sparse.id.sg le' = some (.Vptr bg Ptrofs.zero) →
        Exec.lvalOfField sparseGe Sparse.sgTy f (.Vptr bg Ptrofs.zero) =
          some (bg, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt k)), .Full) →
        Cfrontend.Ctypes.access_mode ty = .By_value chunk →
        Mem.load chunk m bg (Sparse.fofs Ptrofs.zero k) = some x →
        Exec.evalExpr sparseGe empty_env le' m
          (.Efield (.Ederef (.Ecast (.Etempvar sparse.id.sg (tptr Sparse.sgTy)) (tptr Sparse.sgTy))
            Sparse.sgTy) f ty) = some x := by
      intro le' f ty chunk k x hp hlv hmode hld
      simp only [Exec.evalExpr, hp, typeof, cop, Exec.derefLoc,
        show Cfrontend.Ctypes.access_mode Sparse.sgTy = .By_copy from rfl, hlv, hmode, Mem.loadv]
      exact hld
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [hfield le2 _ _ _ _ _ hsg2 (Sparse.lval_v _ _) rfl hsg.v]
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [hfield _ _ _ _ _ _ (by rw [temps_gso _ _ (by decide)]; exact hsg2) (Sparse.lval_d _ _) rfl hsg.d]
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step
    apply wp_set_eval
    rw [hfield _ _ _ _ _ _ (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hsg2)
      (Sparse.lval_e _ _) rfl hsg.e]
    simp only [E0_append]
    have hNH : H.neighbors.size < 2147483648 := by
      have := congrArg (fun g => g.neighbors.size) hHG
      have h' : (graphOf G).neighbors.size < 2147483648 := hgok
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq this) h'
    let le3 := PTree.set sparse.id.e (.Vptr gl.be gl.eo) (PTree.set sparse.id.d (.Vptr gl.bd gl.dofs)
      (PTree.set sparse.id.v (.Vptr gl.bv gl.vo) le2))
    have hT3 : ∀ x, x ≠ sparse.id.m → x ≠ sparse.id.n → x ≠ sparse.id.digraph → x ≠ sparse.id.v →
        x ≠ sparse.id.d → x ≠ sparse.id.e →
        PTree.get x le3 = PTree.get x (snTemps bg bl bp bo bst bc) := fun x h1 h2 h3 h4 h5 h6 => by
      rw [temps_gso _ _ h6, temps_gso _ _ h5, temps_gso _ _ h4, temps_gso _ _ h3, hT1 x h1 h2]
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    refine wp_scanLoop H (by omega) hsg.varr hsg.darr hsg.earr hrd hNH ?_ (temps_gss _ _ _) ?_ ?_ ?_ ?_
    · rw [temps_gso _ _ (by decide)]
      simp (config := {decide := true}) only [le3, le2, le1, le0, temps_gso, temps_gss]
    · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
    · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
    · rw [temps_gso _ _ (by decide), temps_gss]
    intro le4 hi4 ho4
    have hT4 : ∀ x, x ≠ sparse.id.m → x ≠ sparse.id.n → x ≠ sparse.id.digraph → x ≠ sparse.id.v →
        x ≠ sparse.id.d → x ≠ sparse.id.e → x ≠ sparse.id.i → x ≠ sparse.id.ei → x ≠ sparse.id.eilim →
        PTree.get x le4 = PTree.get x (snTemps bg bl bp bo bst bc) := fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
      rw [ho4 x h7 h8 h9, temps_gso _ _ h7, hT3 x h1 h2 h3 h4 h5 h6]
    have hn4 : PTree.get sparse.id.n le4 = some (.Vint (ir n)) := by
      rw [ho4 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide)]
      simp (config := {decide := true}) only [le3, le2, le1, le0, temps_gso, temps_gss]
    have hm4 : PTree.get sparse.id.m le4 = some (.Vint (ir (Harness.wordsOf n : Int))) := by
      rw [ho4 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide)]
      simp (config := {decide := true}) only [le3, le2, le1, temps_gso, temps_gss]
    have hdg4 : PTree.get sparse.id.digraph le4 = some (.Vint (ir 0)) := by
      rw [ho4 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide)]
      simp (config := {decide := true}) only [le3, le2, temps_gso, temps_gss]
    wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hi4, hn4, typeof, cop]
    rw [ir_lt (a := (n : Int)) (b := n) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    rw [ite_eq_right (by simp)]
    apply wp_skip
    simp only [seqPost, Post.after, E0_append]
    -- the workspace
    obtain ⟨hW0, hNW0, hTb0, hSN0⟩ := statics_init hm0
    have nS : ∀ {z : block}, posToNat z < 353 → z ≠ Block.options →
        ¬ (z = Block.options ∨ ¬ Mem.valid_block m₀ z) :=
      fun hz hne h => h.elim hne (fun h => h (valid_init hm0 hz))
    have hD0 : DynAt m Sparse.Block.snwork Sparse.Block.snworkSz 8 0 bg :=
      (hSN0 bg).keep hu0 (nS (by decide) (by decide)) (nS (by decide) (by decide))
        (fun h => absurd h (Nat.lt_irrefl 0))
    have hws : Harness.wordsOf n ≤ 1024 := by
      simp only [Harness.wordsOf, Statement.setwordsNeeded]; omega
    have hM0 : 0 < Harness.wordsOf n := by simp only [Harness.wordsOf, Statement.setwordsNeeded]; omega
    wp_step
    refine Alloc.wp_dynalloc1Z (c := 8) (n := 2 * 500 * Harness.wordsOf n) (elt := tulong)
      (szE := .Ebinop .Omul (.Ebinop .Omul (ci 2 tint) (ci 500 tint) tint) (Refine.tv sparse.id.m) tint)
      Sparse.find_snworkSz
      Sparse.find_snwork rfl hD0 (fun _ _ => by
        simp only [Exec.evalExpr, hm4, Refine.tv, typeof, cop, ir_mul]
        rw [Int.natCast_mul, Int.natCast_mul]; rfl)
      rfl (by omega) (by omega) ?_
    intro le5 m2 capD bD hD hcapD hu2 hbD hg2 ho5
    have eT : ∀ x, x = sparse.id.sg ∨ x = sparse.id.lab ∨ x = sparse.id.ptn ∨ x = sparse.id.orbits ∨
        x = sparse.id.options ∨ x = sparse.id.stats ∨ x = sparse.id.h →
        PTree.get x le5 = PTree.get x (snTemps bg bl bp bo bst bc) := by
      intro x hx
      rw [ho5 x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)]
      apply hT4 <;> rintro rfl <;> revert hx <;> decide
    have hm5 : PTree.get sparse.id.m le5 = some (.Vint (ir (Harness.wordsOf n : Int))) := by
      rw [ho5 _ (by decide) (by decide)]; exact hm4
    have hn5 : PTree.get sparse.id.n le5 = some (.Vint (ir n)) := by
      rw [ho5 _ (by decide) (by decide)]; exact hn4
    have hdg5 : PTree.get sparse.id.digraph le5 = some (.Vint (ir 0)) := by
      rw [ho5 _ (by decide) (by decide)]; exact hdg4
    have hcD : 0 < capD := by omega
    wp_step; wp_step; wp_step
    simp only [nautyCall]
    refine wp_call (vf := .Vptr SparseBlock.nautyFn Ptrofs.zero)
      (targs := [tptr tulong, tptr tint, tptr tint, tptr tulong, tptr tint,
        tptr (.Tstruct dense.id.optionstruct noattr), tptr (.Tstruct dense.id._1024 noattr),
        tptr tulong, tint, tint, tint, tptr tulong]) (tres := .Tvoid) (cc := cc_default)
      (vargs := [.Vptr bg Ptrofs.zero, .Vptr bl Ptrofs.zero, .Vptr bp Ptrofs.zero, nullArg,
        .Vptr bo Ptrofs.zero, .Vptr Block.options Ptrofs.zero, .Vptr bst Ptrofs.zero,
        .Vptr bD Ptrofs.zero, .Vint (ir (2 * 500 * Harness.wordsOf n)), .Vint (ir (Harness.wordsOf n)),
        .Vint (ir n), .Vptr bc Ptrofs.zero]) _ _ (hN capD bD) ?_ ?_ ?_
      (by simp [Common.Globalenvs.Genv.find_funct, SparseEnv.funct_nautyFn]) rfl ?_ ?_
    · rfl
    · simp only [Exec.evalExpr, Exec.lvalOfVar,
        show PTree.get sparse.id.nauty (empty_env : env) = none from rfl,
        Exec.derefLoc, Cfrontend.Ctypes.access_mode]
      rw [show Genv.find_symbol sparseGe.genv_genv sparse.id.nauty = some SparseBlock.nautyFn from
        SparseEnv.find_nautyFn]
    · simp only [Exec.evalExprlist, Exec.evalExpr, Set.pv, Refine.pi, Refine.tv]
      rw [eT sparse.id.sg (by simp), eT sparse.id.lab (by simp), eT sparse.id.ptn (by simp),
        eT sparse.id.orbits (by simp), eT sparse.id.options (by simp), eT sparse.id.stats (by simp),
        hm5, hn5, eT sparse.id.h (by simp)]
      simp (config := {decide := true}) only [snTemps, temps_gso, temps_gss, typeof, cop,
        Exec.lvalOfVar, show PTree.get sparse.id.«nausparse:snwork» (empty_env : env) = none from rfl,
        Sparse.find_snwork, Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv,
        show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, Alloc.Mptr_eq, hD.ptr hcD]
      have h2 : Lib.Integers.Int.mul (Lib.Integers.Int.mul (Lib.Integers.Int.repr (zOfInt 2))
          (Lib.Integers.Int.repr (zOfInt 500))) (ir (Harness.wordsOf n : Int)) =
          ir ((2 * 500 * Harness.wordsOf n : Nat) : Int) := by
        rw [show Lib.Integers.Int.repr (zOfInt 2) = ir 2 from rfl,
          show Lib.Integers.Int.repr (zOfInt 500) = ir 500 from rfl, ir_mul, ir_mul,
          Int.natCast_mul, Int.natCast_mul]; rfl
      rw [h2]; rfl
    · -- `nautySpecG`'s precondition
      have hbDm : ¬ Mem.valid_block m bD := by
        rcases hbD with ⟨h, -⟩ | h
        · omega
        · exact h.1
      have hZ : Alloc.Zeros m2 bD (8 * capD) := by
        rcases hbD with ⟨h, -⟩ | h
        · omega
        · exact h.2
      have hv0 : ∀ {z : block}, posToNat z < 353 → Mem.valid_block m₀ z := fun hz => valid_init hm0 hz
      -- a harness block: valid now, fresh relative to the initial memory
      have nH : ∀ z, Mem.valid_block m z → ¬ Mem.valid_block m₀ z →
          ¬ (z = Sparse.Block.snworkSz ∨ z = Sparse.Block.snwork ∨ (0 < 0 ∧ z = bg) ∨
            (¬ Mem.valid_block m bD ∧ z = bD)) := by
        rintro z hv hf (h | h | ⟨h, -⟩ | ⟨-, rfl⟩)
        · exact hf (h ▸ hv0 (by decide))
        · exact hf (h ▸ hv0 (by decide))
        · exact absurd h (Nat.lt_irrefl 0)
        · exact hbDm hv
      have hH : ∀ z ∈ callerBlocks gl bg bl bp bo bst bc, ¬ (z = Sparse.Block.snworkSz ∨
          z = Sparse.Block.snwork ∨ (0 < 0 ∧ z = bg) ∨ (¬ Mem.valid_block m bD ∧ z = bD)) :=
        fun z hz => nH z (hfresh z hz).2 (hfresh z hz).1
      have nG : ∀ {z : block}, posToNat z < 353 → z ≠ Sparse.Block.snworkSz → z ≠ Sparse.Block.snwork →
          ¬ (z = Sparse.Block.snworkSz ∨ z = Sparse.Block.snwork ∨ (0 < 0 ∧ z = bg) ∨
            (¬ Mem.valid_block m bD ∧ z = bD)) := by
        rintro z hz h1 h2 (h | h | ⟨h, -⟩ | ⟨-, rfl⟩)
        · exact h1 h
        · exact h2 h
        · exact absurd h (Nat.lt_irrefl 0)
        · exact hbDm (hgrow _ (hv0 hz))
      -- the frame since the initial memory
      have hu02 : Unch m₀ m2 (fun z => z = Block.options ∨ z = sparseRep.wsP ∨ z = sparseRep.wsS ∨
          ¬ Mem.valid_block m₀ z) := by
        refine (hu0.mono fun z hz => ?_).trans (hu2.mono fun z hz => ?_)
        · rcases hz with h | h
          · exact .inl h
          · exact .inr (.inr (.inr h))
        · rcases hz with h | h | ⟨h, -⟩ | ⟨hv, rfl⟩
          · exact .inr (.inr (.inl h))
          · exact .inr (.inl h)
          · exact absurd h (Nat.lt_irrefl 0)
          · exact .inr (.inr (.inr fun h => hv (hgrow _ h)))
      have hwg : ∀ z ∈ sparseRep.wglobs, ¬ (z = Block.options ∨ z = sparseRep.wsP ∨ z = sparseRep.wsS ∨
          ¬ Mem.valid_block m₀ z) := by
        intro z hz
        have hz' : z ∈ Dispatch.sparseWGlobs := hz
        simp only [Dispatch.sparseWGlobs, List.mem_cons, List.mem_nil_iff, or_false] at hz'
        rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact fun h => by
            rcases h with h | h | h | h
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact h (hv0 (by decide))
      obtain ⟨hW2, hNW2⟩ := sparseRep.work_unch hW0 hu02 hwg (fun z hz => absurd hz (hNW0 z))
        (fun z hz => hg2 _ (hgrow _ hz))
      obtain ⟨ov, hov⟩ := hob
      refine ⟨rfl, ⟨m₀, topInit_sparse hm0, hu02, fun z hz => hg2 _ (hgrow _ hz),
          fun z hz => ⟨(hfresh z hz).1, hg2 _ (hfresh z hz).2⟩,
          fun h => hbDm (hgrow _ h), fun h => hbDm (hfresh _ h).2⟩,
        hW2, fun z hz => hNW0 z (hNW2 z hz),
        Set.BitTable.unch hTb0 hu02 (by
          rintro (h | h | h | h)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact h (hv0 (by decide))),
        hD, hcapD, hZ, hopt.unch hu2 (nG (by decide) (by decide) (by decide)),
        sparseRep.graph_unch (G := graphOf G) (M := Harness.wordsOf n) ⟨H, hHG, hsg, hrd⟩ hu2
          (fun z hz => hH z (List.mem_append_left _ hz)), hgok,
        hlab.unch hu2 (hH _ (by simp [callerBlocks])), hptn.unch hu2 (hH _ (by simp [callerBlocks])),
        ⟨ov, hov.unch hu2 (hH _ (by simp [callerBlocks]))⟩,
        ⟨SgInit.unch hcpre.1 hu2 (hH _ (by simp [callerBlocks])), hcpre.2⟩,
        perm0_unch hbcp hu2 (hH _ (by simp [callerBlocks])),
        Top.range_perm_unch hst hu2 (hH _ (by simp [callerBlocks])), hpw, hn0, hnmax, hM0,
        by simp only [Harness.wordsOf, Statement.setwordsNeeded]; omega, hws⟩
    · rintro t v m3 ⟨⟨hw, hlab3, hob3, -, f12, f16, f20, f24, f32, f40, f48, f56, hst3, hg3, hwr⟩,
        cl, hcg3, hcgB⟩
      simp only [set_opttemp, seqPost, Post.after]
      have hopt5 : PTree.get sparse.id.options le5 = some (.Vptr Block.options Ptrofs.zero) := by
        rw [eT _ (by simp)]; exact hopts
      obtain ⟨m4, hst4⟩ := Mem.valid_access_store _ _ _ _ (.Vint (ir 0)) hwr
      wp_step; wp_step
      apply wp_assign_eval
      simp only [Exec.evalLvalue, sOptF, Exec.evalExpr, hopt5, hdg5, Refine.tv, typeof, cop,
        Exec.derefLoc, Cfrontend.Ctypes.access_mode, Exec.assignLoc, Mem.storev]
      rw [show Exec.lvalOfField sparseGe (Tstruct sparse.id.optionstruct noattr) sparse.id.digraph
          (Vptr Block.options Ptrofs.zero) = _ from Top.SparseTop.field_oDigraph _ _]
      simp only [Exec.assignLoc, Mem.storev]
      rw [Search.unsigned_add_off Ptrofs.zero (by decide) (by decide),
        show zOfInt (intOfZ (Ptrofs.unsigned (Ptrofs.zero : Lib.Integers.ptrofs)) + 4) = zOfInt 4
          from rfl]
      simp only [cop]
      rw [hst4]
      have hu4 : Unch m3 m4 (· = Block.options) := Unch.store hst4 rfl
      have hvopt : Mem.valid_block m₀ Block.options := valid_init hm0 (by decide)
      have nO : ∀ z ∈ callerBlocks gl bg bl bp bo bst bc, z ≠ Block.options := fun z hz h =>
        (hfresh z hz).1 (h ▸ hvopt)
      refine ⟨m4, Nextelement.free_empty m4, by simpa using hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, Top.range_perm_unch hst3 hu4 (nO _ (by simp [callerBlocks])),
        fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst4 _ (hg3 _ (hg2 _ hz))⟩
      · rw [← hrs.canonlab]; exact hlab3.unch hu4 (nO _ (by simp [callerBlocks]))
      · rw [← hrs.orbits]; exact hob3.unch hu4 (nO _ (by simp [callerBlocks]))
      · refine ⟨cl, ?_⟩
        rw [← hrs.rows]
        exact sparseRep.canon_unch hcg3 hu4 hcgB
      · rw [← hrs.numorbits]; exact f12.unch hu4 (nO _ (by simp [callerBlocks]))
      · rw [← hrs.numgenerators]; exact f16.unch hu4 (nO _ (by simp [callerBlocks]))
      · exact f20.unch hu4 (nO _ (by simp [callerBlocks]))
      · rw [← hrs.numnodes]; exact f24.unch hu4 (nO _ (by simp [callerBlocks]))
      · rw [← hrs.numbadleaves]; exact f32.unch hu4 (nO _ (by simp [callerBlocks]))
      · rw [← hrs.maxlevel]; exact f40.unch hu4 (nO _ (by simp [callerBlocks]))
      · rw [← hrs.tctotal]; exact f48.unch hu4 (nO _ (by simp [callerBlocks]))
      · rw [← hrs.canupdates]; exact f56.unch hu4 (nO _ (by simp [callerBlocks]))

end NautyVerified.Proofs.Sparsenauty
