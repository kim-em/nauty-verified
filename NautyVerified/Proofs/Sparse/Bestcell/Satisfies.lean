import NautyVerified.Proofs.Sparse.Bestcell.CoreSat
import NautyVerified.Proofs.Sparse.Prep
import NautyVerified.Spec.Processnode

/-!
# `bestcell_sg` meets its specification

`bestcell_satisfies`: nausparse.c's `bestcell_sg` meets `bestcellSpec`. The
four `DYNALLOC1`s (`wp_dynW`), the twelve stores of `bestcell_sg_core`'s arguments into
`nv_bcsg_arg` (`wp_bcsgArgs`), `nv_sg_e0` for a graph without edges (`wp_e0FixB`), then
`return (int)bestcell_sg_core(&nv_bcsg_arg);` (`wp_coreCall`, the one use of `coreSpec`, which
`bestcellSgCore_satisfies` proves for the C function).
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse NautyVerified.Program
open NautyVerified.Proofs.Sparse.Isautom (sk tv tl iat lat cast_l_i)
open NautyVerified.Proofs.Alloc (DynAt Keep)
open Hex.GraphIso.Nauty.Sparse (Graph)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

local notation "NB" => Refine.Block.nvBcsgArg

variable {xi : ExternalCalls}

def entryTemps (bsg : block) (sofs : ptrofs) (bl : block) (lofs : ptrofs) (bp : block)
    (pofs : ptrofs) (level tcLevel M n : Nat) : temp_env :=
  PTree.set id.n (.Vint (ir n)) (PTree.set sparse.id.m (.Vint (ir M))
    (PTree.set sparse.id.tc_level (.Vint (ir tcLevel)) (PTree.set id.level (.Vint (ir level))
      (PTree.set id.ptn (.Vptr bp pofs) (PTree.set id.lab (.Vptr bl lofs)
        (PTree.set id.g (.Vptr bsg sofs) (create_undef_temps FW.fn_temps)))))))

theorem fset_cases {α : Type} (f : Fin 4 → α) (x0 x1 x2 x3 : α) :
    fset (fset (fset (fset f 0 x0) 1 x1) 2 x2) 3 x3 0 = x0 ∧
    fset (fset (fset (fset f 0 x0) 1 x1) 2 x2) 3 x3 1 = x1 ∧
    fset (fset (fset (fset f 0 x0) 1 x1) 2 x2) 3 x3 2 = x2 ∧
    fset (fset (fset (fset f 0 x0) 1 x1) 2 x2) 3 x3 3 = x3 := by
  simp [fset]

theorem fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ k, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3


/-- Where `bestcell_sg_core` reads `e`: `nv_sg_e0` for a graph without edges. -/
def eB (be : block) (k : Nat) : block := if k = 0 then Refine.Block.nvSgE0 else be
def eO (eo : ptrofs) (k : Nat) : ptrofs := if k = 0 then Ptrofs.zero else eo
def eL (k : Nat) : Nat := if k = 0 then 1 else k

/-- What the twelve stores leave in `nv_bcsg_arg`, the last first. -/
def storedFields (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (nde : Nat) (bl : block) (lofs : ptrofs) (bp : block) (pofs : ptrofs) (level n : Nat)
    (w : Fin 4 → block) : List (Nat × memory_chunk × val) :=
  [(84, .Mint32, .Vint (ir n)), (80, .Mint32, .Vint (ir level)), (72, .Mint64, .Vlong (lr nde)),
   (64, .Mint64, .Vptr (w 3) Ptrofs.zero), (56, .Mint64, .Vptr (w 2) Ptrofs.zero),
   (48, .Mint64, .Vptr (w 1) Ptrofs.zero), (40, .Mint64, .Vptr (w 0) Ptrofs.zero),
   (32, .Mint64, .Vptr bp pofs), (24, .Mint64, .Vptr bl lofs), (16, .Mint64, .Vptr be eo),
   (8, .Mint64, .Vptr bd dofs), (0, .Mint64, .Vptr bv vo)]

/-- `bestcell_sg`'s twelve stores into `nv_bcsg_arg`. -/
theorem wp_bcsgArgs {Q : Logic.Post} {le : temp_env} {m : mem} {rest : statement} {n : Nat}
    {bsg : block} {sofs : ptrofs} {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs}
    {be : block} {eo : ptrofs} {nde : Nat} {bl : block} {lofs : ptrofs} {bp : block}
    {pofs : ptrofs} {level : Nat} {w : Fin 4 → block}
    (hg : PTree.get id.g le = some (.Vptr bsg sofs))
    (hv : PTree.get id.v le = some (.Vptr bv vo))
    (hd : PTree.get id.d le = some (.Vptr bd dofs))
    (he : PTree.get id.e le = some (.Vptr be eo))
    (hl : PTree.get id.lab le = some (.Vptr bl lofs))
    (hp : PTree.get id.ptn le = some (.Vptr bp pofs))
    (hlv : PTree.get id.level le = some (.Vint (ir level)))
    (hn : PTree.get id.n le = some (.Vint (ir n)))
    (hptr : ∀ k, Mem.load .Mint64 m (wp k) (zOfInt 0) = some (.Vptr (w k) Ptrofs.zero))
    (hnde : Mem.load .Mint64 m bsg (fofs sofs 0) = some (.Vlong (lr nde))) (hbsg : bsg ≠ NB)
    (hc : BcPerm m)
    (hQ : ∀ m', BFieldsAt m' (storedFields bv vo bd dofs be eo nde bl lofs bp pofs level n w) →
      BcPerm m' → Unch m m' (· = NB) → Alloc.KeepA m m' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Wp xi sge FW rest Q empty_env le m') :
    Wp xi sge FW (bcsgArgs rest) Q empty_env le m := by
  have hf0 : BFieldsAt m [] := fun _ h => absurd h List.not_mem_nil
  have gp : ∀ k, wp k ≠ NB := by decide
  have gv : ∀ {m'}, Unch m m' (· = NB) → ∀ (k : Fin 4) (x : ident),
      Genv.find_symbol sge.genv_genv x = some (wp k) →
      Exec.evalExpr sge empty_env le m' (.Evar x (tptr tint)) = some (.Vptr (w k) Ptrofs.zero) :=
    fun hu k x hx => eval_gvar hx (by rw [hu.load _ _ _ (gp k)]; exact hptr k)
  refine wp_setFieldBAcc hf0 hc (Unch.refl _ _) (Alloc.KeepA.refl _) (fun _ h => h) field_v rfl
    (by simp only [Exec.evalExpr]; exact hv) rfl rfl (by decide) (by decide) (by rfl) ?_
  intro m1 hf1 hc1 hu1 hk1 hv1
  refine wp_setFieldBAcc hf1 hc1 hu1 hk1 hv1 field_d rfl
    (by simp only [Exec.evalExpr]; exact hd) rfl rfl (by decide) (by decide) (by rfl) ?_
  intro m2 hf2 hc2 hu2 hk2 hv2
  refine wp_setFieldBAcc hf2 hc2 hu2 hk2 hv2 field_e rfl
    (by simp only [Exec.evalExpr]; exact he) rfl rfl (by decide) (by decide) (by rfl) ?_
  intro m3 hf3 hc3 hu3 hk3 hv3
  refine wp_setFieldBAcc hf3 hc3 hu3 hk3 hv3 field_lab rfl
    (by simp only [Exec.evalExpr]; exact hl) rfl rfl (by decide) (by decide) (by rfl) ?_
  intro m4 hf4 hc4 hu4 hk4 hv4
  refine wp_setFieldBAcc hf4 hc4 hu4 hk4 hv4 field_ptn rfl
    (by simp only [Exec.evalExpr]; exact hp) rfl rfl (by decide) (by decide) (by rfl) ?_
  intro m5 hf5 hc5 hu5 hk5 hv5
  refine wp_setFieldBAcc hf5 hc5 hu5 hk5 hv5 field_w1 rfl (gv hu5 0 _ find_work1) rfl rfl
    (by decide) (by decide) (by rfl) ?_
  intro m6 hf6 hc6 hu6 hk6 hv6
  refine wp_setFieldBAcc hf6 hc6 hu6 hk6 hv6 field_w2 rfl (gv hu6 1 _ find_work2) rfl rfl
    (by decide) (by decide) (by rfl) ?_
  intro m7 hf7 hc7 hu7 hk7 hv7
  refine wp_setFieldBAcc hf7 hc7 hu7 hk7 hv7 field_w3 rfl (gv hu7 2 _ find_work3) rfl rfl
    (by decide) (by decide) (by rfl) ?_
  intro m8 hf8 hc8 hu8 hk8 hv8
  refine wp_setFieldBAcc hf8 hc8 hu8 hk8 hv8 field_w4 rfl (gv hu8 3 _ find_work4) rfl rfl
    (by decide) (by decide) (by rfl) ?_
  intro m9 hf9 hc9 hu9 hk9 hv9
  refine wp_setFieldBAcc hf9 hc9 hu9 hk9 hv9 field_elen rfl
    (Sparse.eval_sgField hg (lval_nde _ _) rfl (by rw [hu9.load _ _ _ hbsg]; exact hnde)) rfl rfl
    (by decide) (by decide) (by rfl) ?_
  intro m10 hf10 hc10 hu10 hk10 hv10
  refine wp_setFieldBAcc hf10 hc10 hu10 hk10 hv10 field_level rfl
    (by simp only [Exec.evalExpr, tv]; exact hlv) rfl rfl (by decide) (by decide) (by rfl) ?_
  intro m11 hf11 hc11 hu11 hk11 hv11
  refine wp_setFieldBAcc hf11 hc11 hu11 hk11 hv11 field_n rfl
    (by simp only [Exec.evalExpr, tv]; exact hn) rfl rfl (by decide) (by decide) (by rfl) ?_
  intro m12 hf12 hc12 hu12 hk12 hv12
  exact hQ m12 hf12 hc12 hu12 hk12 hv12

/-- A field apart from `e` and `elen`. -/
def notEB (x : Nat × memory_chunk × val) : Bool :=
  Refine.SgApart 16 .Mint64 x && Refine.SgApart 72 .Mint64 x

/-- `if (nv_bcsg_arg.elen == 0) { nv_bcsg_arg.e = nv_sg_e0; nv_bcsg_arg.elen = 1; }` -/
theorem wp_e0FixB {Q : Logic.Post} {le : temp_env} {m : mem} {fs : List (Nat × memory_chunk × val)}
    {be : block} {eo : ptrofs} {nde : Nat}
    (hf : BFieldsAt m fs) (hc : BcPerm m)
    (hl : Mem.load .Mint64 m NB (zOfInt 72) = some (.Vlong (lr nde)))
    (he : Mem.load .Mint64 m NB (zOfInt 16) = some (.Vptr be eo)) (hnde : nde < 2 ^ 63)
    (hQ : ∀ m', BFieldsAt m' ((72, .Mint64, .Vlong (lr (eL nde))) ::
        (16, .Mint64, .Vptr (eB be nde) (eO eo nde)) :: fs.filter notEB) →
      BcPerm m' → Unch m m' (· = NB) → Alloc.KeepA m m' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal E0 empty_env le m') :
    Wp xi sge FW e0Fix Q empty_env le m := by
  have hff : BFieldsAt m (fs.filter notEB) := fun x hx => hf x (List.mem_filter.1 hx).1
  have hfa : (fs.filter notEB).all (Refine.SgApart 16 .Mint64) = true := List.all_eq_true.2 fun x hx => by
    have := (List.mem_filter.1 hx).2
    simp only [notEB, Bool.and_eq_true] at this
    exact this.1
  have hfb : (fs.filter notEB).all (Refine.SgApart 72 .Mint64) = true := List.all_eq_true.2 fun x hx => by
    have := (List.mem_filter.1 hx).2
    simp only [notEB, Bool.and_eq_true] at this
    exact this.2
  apply wp_if_eval
  rw [Exec.evalExpr, eval_bf field_elen (by decide) rfl hl]
  simp only [Exec.evalExpr, typeof, cop]
  have heq := Sparse.Prep.eq_lr (a := nde) (b := 0) hnde (by decide)
  simp only [Int.natCast_zero] at heq
  rw [show Lib.Integers.Int.repr (zOfInt 0) = ir 0 from rfl, cast_int_long_ir (by unfold InInt; omega), heq]
  by_cases h0 : nde = 0
  · subst h0
    simp only [decide_true, ite_true]
    wp_step
    refine wp_setFieldB (v := .Vptr Refine.Block.nvSgE0 Ptrofs.zero) field_e (by decide) rfl ?_ rfl
      (hc.access (by decide) (by decide)) ?_
    · simp only [Exec.evalExpr, Exec.lvalOfVar,
        show PTree.get sparse.id.«nausparse:nv_sg_e0» (empty_env : env) = none from rfl,
        Refine.find_nvSgE0, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
    intro m1 hst1
    simp only [E0_append]
    have hc1 := hc.store hst1
    refine wp_setFieldB (v := .Vint (ir 1)) (v' := .Vlong (lr 1)) field_elen (by decide) rfl rfl rfl
      (hc1.access (by decide) (by decide)) ?_
    intro m2 hst2
    have f1 := hff.store hst1 rfl hfa
    refine hQ m2 (f1.store hst2 rfl ?_) (hc1.store hst2)
      ((Unch.store hst1 (S := (· = NB)) rfl).trans (Unch.store hst2 (S := (· = NB)) rfl))
      ((Alloc.KeepA.store hst1 (by rw [intOfZ_zOfInt]; omega)).trans
        (Alloc.KeepA.store hst2 (by rw [intOfZ_zOfInt]; omega)))
      (fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst2 _ (Mem.store_valid_block_1 _ _ _ _ _ _ hst1 _ h))
    simp only [List.all_cons, hfb, Bool.and_true]
    decide
  · simp only [h0, decide_false]
    apply wp_skip
    refine hQ m (fun x hx => ?_) hc (Unch.refl _ _) (Alloc.KeepA.refl _) (fun _ h => h)
    simp only [eL, eB, eO, h0, ite_false, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hl
    · exact he
    · exact hff x hx

/-- The `int` cast of a small `long`. -/
theorem repr_unsigned_lr {c : Nat} (hc : c < 2147483648) :
    Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned (lr c)) = ir c := by
  apply bv32_inj.1
  rw [bv32_repr, bv32_repr, intOfZ_Int64_unsigned, bv64_repr, intOfZ_zOfInt]
  congr 1
  rw [BitVec.toNat_ofInt]
  omega

theorem cast_li {x : Lib.Integers.int64} {m : mem} :
    Cfrontend.Cop.sem_cast (.Vlong x) tlong tint m =
      some (.Vint (Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned x))) := rfl

/-- `return (int)bestcell_sg_core(&nv_bcsg_arg);`: the one use of `coreSpec`. -/
theorem wp_coreCall {Q : Logic.Post} {le : temp_env} {m : mem} {n : Nat} {G : Hex.SparseGraph n}
    {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat}
    {bl : block} {lofs : ptrofs} {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat}
    {level : Nat} {w : Fin 4 → block}
    (hf : BFieldsAt m (bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w))
    (hpre : CorePre m G bv vo bd dofs be eo elen bl lofs lab bp pofs ptn level w)
    (hQ : ∀ m', CorePost m m' w n →
      Q.ret E0 (.Vint (ir (Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level : Int))) m') :
    Wp xi sge FW coreCall Q empty_env le m := by
  wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Refine.Block.bcsgCore Ptrofs.zero) (targs := [tptr bcsgT])
    (tres := tlong) (cc := cc_default) _ (coreSpec G bv vo bd dofs be eo elen bl lofs lab bp pofs ptn level w)
    (bestcellSgCore_satisfies G bv vo bd dofs be eo elen bl lofs lab bp pofs ptn level w) rfl ?_ ?_ ?_ rfl
    ⟨rfl, hf, hpre⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get sparse.id.bestcell_sg_core (empty_env : env) = none from rfl,
      Refine.find_bcsgCore, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_bcsgArg, typeof]
    rfl
  · simp [Genv.find_funct, Refine.funct_bcsgCore]
  rintro t v m' ⟨rfl, rfl, hle, hpost⟩
  simp only [set_opttemp, seqPost, Logic.Post.after, E0_append]
  apply wp_return_some_eval
  have hr : Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level < 2147483648 := by
    have := hpre.nlt; omega
  simp only [Exec.evalExpr, temps_gss, typeof, cop, sparse.fn.«nausparse:bestcell_sg».fn_return_eq,
    Isautom.free_empty, cast_li, repr_unsigned_lr hr]
  exact hQ m' hpost.1

theorem bestcell_satisfies {n : Nat} (G : Hex.SparseGraph n) (bsg : block) (sofs : ptrofs)
    (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs) (bl : block)
    (lofs : ptrofs) (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat)
    (level tcLevel M : Nat) (c : Fin 4 → Nat) (b : Fin 4 → block) :
    Satisfies xi sge (.Internal FW)
      (bestcellSpec G bsg sofs bv vo bd dofs be eo bl lofs lab bp pofs ptn level tcLevel M c b) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = entryTemps bsg sofs bl lofs bp pofs level tcLevel M n ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, entryTemps bsg sofs bl lofs bp pofs level tcLevel M n, m,
      ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hpre⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [sparse.fn.«nausparse:bestcell_sg».fn_body_eq, body_eq]
    simp only [body]
    have hn0 := hpre.n0
    have hnlt := hpre.nlt
    let E := entryTemps bsg sofs bl lofs bp pofs level tcLevel M n
    wp_step
    refine Testcanlab.wp_vde (p := id.g) (by simp (config := {decide := true}) only [E, entryTemps,
      temps_gso, temps_gss]) (by decide) (by decide) hpre.graph.v hpre.graph.d hpre.graph.e ?_
    let le0 := PTree.set id.e (.Vptr be eo) (PTree.set id.d (.Vptr bd dofs) (PTree.set id.v (.Vptr bv vo) E))
    have hn0' : PTree.get id.n le0 = some (.Vint (ir n)) := by
      simp (config := {decide := true}) only [le0, E, entryTemps, temps_gso, temps_gss]
    wp_step
    refine wp_dynW 0 find_work1Sz find_work1 hpre.works hn0' hnlt ?_
    intro le1 m1 cap1 b1 hW1 hc1 ho1 hu1 hf1 hz1 hg1 ht1
    have hn1 : PTree.get id.n le1 = some (.Vint (ir n)) := by
      rw [ht1 _ (by decide) (by decide)]; exact hn0'
    wp_step
    refine wp_dynW 1 find_work2Sz find_work2 hW1 hn1 hnlt ?_
    intro le2 m2 cap2 b2 hW2 hc2 ho2 hu2 hf2 hz2 hg2 ht2
    have hn2 : PTree.get id.n le2 = some (.Vint (ir n)) := by
      rw [ht2 _ (by decide) (by decide)]; exact hn1
    wp_step
    refine wp_dynW 2 find_work3Sz find_work3 hW2 hn2 hnlt ?_
    intro le3 m3 cap3 b3 hW3 hc3 ho3 hu3 hf3 hz3 hg3 ht3
    have hn3 : PTree.get id.n le3 = some (.Vint (ir n)) := by
      rw [ht3 _ (by decide) (by decide)]; exact hn2
    wp_step
    refine wp_dynW 3 find_work4Sz find_work4 hW3 hn3 hnlt ?_
    intro le4 m4 cap4 b4 hW4 hc4 ho4 hu4 hf4 hz4 hg4 ht4
    -- the four pairs
    obtain ⟨C, hCd⟩ : ∃ C, C = fset (fset (fset (fset c 0 cap1) 1 cap2) 2 cap3) 3 cap4 := ⟨_, rfl⟩
    obtain ⟨B, hBd⟩ : ∃ B, B = fset (fset (fset (fset b 0 b1) 1 b2) 2 b3) 3 b4 := ⟨_, rfl⟩
    rw [← hCd, ← hBd] at hW4 ho4
    have hg : ∀ z, Mem.valid_block m z → Mem.valid_block m4 z := fun z h => hg4 _ (hg3 _ (hg2 _ (hg1 _ h)))
    have hO : Orig m c b C B :=
      ((ho1.trans ho2 hg1).trans ho3 (fun z h => hg2 _ (hg1 _ h))).trans ho4
        (fun z h => hg3 _ (hg2 _ (hg1 _ h)))
    have hU : Unch m m4 (worksSet m c b) :=
      ((hu1.trans (hu2.mono (worksSet_mono ho1 hg1))).trans
        (hu3.mono (worksSet_mono (ho1.trans ho2 hg1) (fun z h => hg2 _ (hg1 _ h))))).trans
        (hu4.mono (worksSet_mono ((ho1.trans ho2 hg1).trans ho3 (fun z h => hg2 _ (hg1 _ h)))
          (fun z h => hg3 _ (hg2 _ (hg1 _ h)))))
    have hCn : ∀ k, n ≤ C k := by
      obtain ⟨e0, e1, e2, e3⟩ := fset_cases c cap1 cap2 cap3 cap4
      refine fin4_all ?_ ?_ ?_ ?_
      · rw [hCd, e0]; omega
      · rw [hCd, e1]; omega
      · rw [hCd, e2]; omega
      · rw [hCd, e3]; omega
    have hC0 : ∀ k, 0 < C k := fun k => by have := hCn k; omega
    have hH4 : HitsOk m (c 2) (b 2) → HitsOk m4 (C 2) (B 2) := fun hH => by
      have h1 := hits_other hpre.works (k := 0) (by decide) hf1 hH
      have h2 := hits_other hW1 (k := 1) (by decide) hf2 (by simpa [fset] using h1)
      have h3 := hits_new hW3 (by omega) (by simpa [fset] using h2) hz3
      have h4 := hits_other hW3 (k := 3) (by decide) hf4 (by simpa [fset] using h3)
      rw [hCd, hBd]; simpa [fset] using h4
    have hc1' : 0 < cap1 := by omega
    have hc2' : 0 < cap2 := by omega
    have hc3' : 0 < cap3 := by omega
    have hc4' : 0 < cap4 := by omega
    have hW4' : Works m4 (fset (fset (fset (fset c 0 cap1) 1 cap2) 2 cap3) 3 cap4)
        (fset (fset (fset (fset b 0 b1) 1 b2) 2 b3) 3 b4) := by rw [← hCd, ← hBd]; exact hW4
    have hI4 : ∀ k : Fin 4, IntsOk m (c k) (b k) → IntsOk m4 (C k) (B k) := by
      refine fin4_all ?_ ?_ ?_ ?_
      · intro hI
        have h1 := ints_new hW1 hc1' hI hz1
        have h2 := ints_other hW1 (j := 1) (k := 0) (by decide) hf2 (by simpa [fset] using h1)
        have h3 := ints_other hW2 (j := 2) (k := 0) (by decide) hf3 (by simpa [fset] using h2)
        have h4 := ints_other hW3 (j := 3) (k := 0) (by decide) hf4 (by simpa [fset] using h3)
        rw [hCd, hBd]; simpa [fset] using h4
      · intro hI
        have h1 := ints_other hpre.works (j := 0) (k := 1) (by decide) hf1 hI
        have h2 := ints_new hW2 hc2' (by simpa [fset] using h1) hz2
        have h3 := ints_other hW2 (j := 2) (k := 1) (by decide) hf3 (by simpa [fset] using h2)
        have h4 := ints_other hW3 (j := 3) (k := 1) (by decide) hf4 (by simpa [fset] using h3)
        rw [hCd, hBd]; simpa [fset] using h4
      · intro hI
        have h1 := ints_other hpre.works (j := 0) (k := 2) (by decide) hf1 hI
        have h2 := ints_other hW1 (j := 1) (k := 2) (by decide) hf2 (by simpa [fset] using h1)
        have h3 := ints_new hW3 hc3' (by simpa [fset] using h2) hz3
        have h4 := ints_other hW3 (j := 3) (k := 2) (by decide) hf4 (by simpa [fset] using h3)
        rw [hCd, hBd]; simpa [fset] using h4
      · intro hI
        have h1 := ints_other hpre.works (j := 0) (k := 3) (by decide) hf1 hI
        have h2 := ints_other hW1 (j := 1) (k := 3) (by decide) hf2 (by simpa [fset] using h1)
        have h3 := ints_other hW2 (j := 2) (k := 3) (by decide) hf3 (by simpa [fset] using h2)
        have h4 := ints_new hW4' hc4' (by simpa [fset] using h3) hz4
        rw [hCd, hBd]; simpa [fset] using h4
    have hle4 : ∀ x, x ≠ idOf 703 → x ≠ idOf 704 → x ≠ idOf 705 → x ≠ idOf 706 → x ≠ idOf 707 →
        x ≠ idOf 708 → x ≠ idOf 709 → x ≠ idOf 710 → PTree.get x le4 = PTree.get x le0 :=
      fun x a1 a2 a3 a4 a5 a6 a7 a8 => by
        rw [ht4 _ a7 a8, ht3 _ a5 a6, ht2 _ a3 a4, ht1 _ a1 a2]
    have hn4 : PTree.get id.n le4 = some (.Vint (ir n)) := by
      rw [hle4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact hn0'
    have hptr : ∀ k, Mem.load .Mint64 m4 (wp k) (zOfInt 0) = some (.Vptr (B k) Ptrofs.zero) :=
      fun k => (hW4.dyn k).ptr (hC0 k)
    have hcall : ∀ z ∈ [bsg, bv, bd, be, bl, bp], Apart m c b z := hpre.caller
    -- the stores into `nv_bcsg_arg`
    have hBN : ∀ k, B k ≠ NB := fun k => by
      rcases hO k with ⟨e1, e2⟩ | hnv
      · rw [e2]; exact (hpre.gsep k (e1 ▸ hC0 k)).1
      · exact fun h => hnv (h ▸ hpre.bc.valid)
    have hBE : ∀ k, B k ≠ Refine.Block.nvSgE0 := fun k => by
      rcases hO k with ⟨e1, e2⟩ | hnv
      · rw [e2]; exact (hpre.gsep k (e1 ▸ hC0 k)).2
      · exact fun h => hnv (h ▸ hpre.e0.valid)
    have nWS : ∀ z, (∀ k, 0 < c k → b k ≠ z) → Mem.valid_block m z → z ∉ wglobs →
        ¬ worksSet m c b z := by
      rintro z hb hv hg (h | ⟨k, hk, rfl⟩ | h)
      · exact hg h
      · exact hb k hk rfl
      · exact h hv
    have hNBw : ¬ worksSet m c b NB :=
      nWS _ (fun k hk => (hpre.gsep k hk).1) hpre.bc.valid (by decide)
    have hE0w : ¬ worksSet m c b Refine.Block.nvSgE0 :=
      nWS _ (fun k hk => (hpre.gsep k hk).2) hpre.e0.valid (by decide)
    have hbc4 : BcPerm m4 := hpre.bc.unch hU hNBw
    have he04 : E0Int m4 := hpre.e0.unch hU hE0w
    have nA : ∀ z ∈ [bsg, bv, bd, be, bl, bp], ¬ worksSet m c b z := fun z hz =>
      (hcall z hz).not_mem
    have nN : ∀ z ∈ [bsg, bv, bd, be, bl, bp], z ≠ NB := fun z hz => (hcall z hz).nb
    have g4 : ∀ x, x ∈ [id.g, id.v, id.d, id.e, id.lab, id.ptn, id.level, id.n] →
        PTree.get x le4 = PTree.get x le0 := by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hle4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
    have hfit := hpre.graph.earr.fits
    have hbase := hpre.graph.earr.base_nonneg
    have c4 : csize .Mint32 = 4 := rfl
    rw [c4] at hfit
    refine wp_bcsgArgs (bsg := bsg) (sofs := sofs) (bv := bv) (vo := vo) (bd := bd) (dofs := dofs)
      (be := be) (eo := eo) (bl := bl) (lofs := lofs) (bp := bp) (pofs := pofs) (level := level)
      (nde := G.neighbors.size) (w := B)
      (by rw [g4 _ (by simp)]; simp (config := {decide := true}) only [le0, E, entryTemps, temps_gso, temps_gss])
      (by rw [g4 _ (by simp)]; simp (config := {decide := true}) only [le0, temps_gso, temps_gss])
      (by rw [g4 _ (by simp)]; simp (config := {decide := true}) only [le0, temps_gso, temps_gss])
      (by rw [g4 _ (by simp)]; simp (config := {decide := true}) only [le0, temps_gss])
      (by rw [g4 _ (by simp)]; simp (config := {decide := true}) only [le0, E, entryTemps, temps_gso, temps_gss])
      (by rw [g4 _ (by simp)]; simp (config := {decide := true}) only [le0, E, entryTemps, temps_gso, temps_gss])
      (by rw [g4 _ (by simp)]; simp (config := {decide := true}) only [le0, E, entryTemps, temps_gso, temps_gss])
      hn4 hptr (by rw [hU.load _ _ _ (nA bsg (by simp))]; exact hpre.graph.nde) (nN bsg (by simp))
      hbc4 ?_
    intro m5 hf5 hc5 hu5 hk5 hv5
    wp_step; wp_step; wp_step
    refine wp_e0FixB (be := be) (eo := eo) (nde := G.neighbors.size) hf5 hc5
      (hf5 (72, .Mint64, .Vlong (lr G.neighbors.size)) (by simp [storedFields]))
      (hf5 (16, .Mint64, .Vptr be eo) (by simp [storedFields])) (by omega) ?_
    intro m6 hf6 hc6 hu6 hk6 hv6
    simp only [E0_append]
    have hu56 := hu5.trans hu6
    have nNB : ∀ z ∈ [bv, bd, be, bl, bp], ¬ (z = NB) := fun z hz => nN z (List.mem_cons_of_mem _ hz)
    have nWB : ∀ z ∈ [bv, bd, be, bl, bp], ¬ worksSet m c b z := fun z hz => nA z (List.mem_cons_of_mem _ hz)
    have hfields : BFieldsAt m6 (bcsgFields bv vo bd dofs (eB be G.neighbors.size)
        (eO eo G.neighbors.size) (eL G.neighbors.size) bl lofs bp pofs level n B) := by
      have s8 : Common.Memdata.size_chunk_nat .Mint64 = 8 := rfl
      have s4 : Common.Memdata.size_chunk_nat .Mint32 = 4 := rfl
      intro x hx
      apply hf6
      simp only [bcsgFields, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [storedFields, notEB, Refine.SgApart, s8, s4]
    have ez : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := by
      rw [show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, intOfZ_zOfInt]
    have hcore : CorePre m6 G bv vo bd dofs (eB be G.neighbors.size) (eO eo G.neighbors.size)
        (eL G.neighbors.size) bl lofs lab bp pofs ptn level B :=
      { varr := (hpre.graph.varr.unch hU (nWB bv (by simp))).unch hu56 (nNB bv (by simp))
        darr := (hpre.graph.darr.unch hU (nWB bd (by simp))).unch hu56 (nNB bd (by simp))
        earr := by
          by_cases h0 : G.neighbors.size = 0
          · simp only [eB, eO, h0, ite_true]
            obtain ⟨x0, hx0⟩ := he04.unch hu56 (by decide)
            have hs := hx0.slice 0 0 (by omega)
            rw [ez]
            simp only [Int.mul_zero, Int.add_zero, Int.natCast_zero] at hs
            exact hs.congr fun i hi => absurd hi (Nat.not_lt_zero _)
          · simp only [eB, eO, h0, ite_false]
            exact (hpre.graph.earr.unch hU (nWB be (by simp))).unch hu56 (nNB be (by simp))
        eint := by
          by_cases h0 : G.neighbors.size = 0
          · simp only [eB, eO, eL, h0, ite_true]
            obtain ⟨x0, hx0⟩ := he04.unch hu56 (by decide)
            exact ⟨fun _ => x0, by rw [ez]; exact hx0⟩
          · simp only [eB, eO, eL, h0, ite_false]
            exact ⟨fun j => ir ((Graph.ofGraph G).neighbor j : Int),
              (hpre.graph.earr.unch hU (nWB be (by simp))).unch hu56 (nNB be (by simp))⟩
        elenEq := by simp only [eL]
        larr := (hpre.larr.unch hU (nWB bl (by simp))).unch hu56 (nNB bl (by simp))
        lsmall := hpre.lsmall
        lonto := hpre.lonto
        parr := (hpre.parr.unch hU (nWB bp (by simp))).unch hu56 (nNB bp (by simp))
        psize := hpre.psize
        psmall := hpre.psmall
        plast := hpre.plast
        levlt := hpre.levlt
        wA := fun k => by
          obtain ⟨W, hW⟩ := (hI4 k (hpre.wints k)).head (hCn k)
          exact ⟨W, hW.unch hu56 (hBN k)⟩
        wdist := fun k k' h => hW4.distinct k k' h (hC0 k) (hC0 k')
        wapart := fun k z hz => by
          have hz' : z ∈ [bv, bd, be, bl, bp] ∨ z = Refine.Block.nvSgE0 := by
            simp only [eB] at hz
            split at hz
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
            · exact .inl hz
          rcases hz' with hz' | rfl
          · have hA := hcall z (List.mem_cons_of_mem _ hz')
            rcases hO k with ⟨e1, e2⟩ | hnv
            · rw [e2]; exact fun h => hA.blk k (e1 ▸ hC0 k) h.symm
            · exact fun h => hnv (h ▸ hA.valid)
          · exact hBE k
        rdist := by
          have r := hpre.rdist
          have e0 := hpre.re0
          simp only [eB]
          split
          · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, ne_eq] at r e0 ⊢
            exact ⟨⟨r.1.1, e0.1, r.1.2.2.1, r.1.2.2.2⟩, ⟨e0.2.1, r.2.1.2.1, r.2.1.2.2⟩,
              ⟨fun h => e0.2.2.1 h.symm, fun h => e0.2.2.2 h.symm⟩, r.2.2.2⟩
          · exact r
        rnb := fun z hz => by
          simp only [eB] at hz
          split at hz
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact nNB _ (by simp)
            · exact nNB _ (by simp)
            · decide
            · exact nNB _ (by simp)
            · exact nNB _ (by simp)
          · exact nNB z hz
        wnb := hBN
        n0 := hn0
        nlt := hnlt }
    refine wp_coreCall hfields hcore ?_
    intro m' ⟨hmod, hik, hH, hgv⟩
    refine ⟨rfl, rfl, ?_⟩
    have nB : ∀ z ∈ wglobs, ¬ (z = NB ∨ ∃ k, z = B k) := fun z hz h => by
      rcases h with rfl | ⟨k, rfl⟩
      · exact absurd hz (by decide)
      · exact hW4.apart k (hC0 k) hz
    have hU' : Unch m4 m' (fun z => z = NB ∨ ∃ k, z = B k) :=
      (hu56.mono fun _ h => .inl h).trans (hmod.1.mono fun _ h => .inr h)
    refine ⟨C, B, ⟨fun k => (hW4.dyn k).keep hU' (nB _ (wp_mem k)) (nB _ (ws_mem k))
        (fun _ => (Alloc.Keep.unch hu56 (hBN k)).trans (hmod.2 k)), hW4.apart, hW4.distinct⟩, hO,
      (hU.mono fun _ h => .inl h).trans ((hu56.mono fun _ h => .inr h).trans
        (hmod.1.mono fun z h => .inl (worksSet_of hO hC0 z h))),
      fun z h => hgv _ (hv6 _ (hv5 _ (hg _ h))),
      fun _ => hc6.unch hmod.1 (fun ⟨k, e⟩ => hBN k e.symm),
      fun hH0 => hH (C 2) (hCn 2) ((hH4 hH0).unch hu56 (hBN 2)),
      fun k hk hI => hik k hk _ ((hI4 k hI).unch hu56 (hBN k))⟩

end NautyVerified.Proofs.Sparse.Bestcell
