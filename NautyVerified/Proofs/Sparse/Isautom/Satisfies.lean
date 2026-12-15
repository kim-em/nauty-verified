import NautyVerified.Proofs.Sparse.Isautom.Call
import NautyVerified.Proofs.Sparse.IsautomSgCore.C.Satisfies
import NautyVerified.Proofs.Sparse.Isautom.Loops
import HexGraphIso.Nauty.Sparse.Autom

/-!
# `isautom_sg` meets its specification

`isautomSpec`: called with `digraph = FALSE` on a sparse graph `G` (`SparseGraphAt`) and an
array `perm` of vertices, nausparse.c's `isautom_sg` returns HexGraphIso's
`Sparse.isautom (ofGraph G) perm` (as 1 or 0), emitting no events and changing only the marks
(`MarksAt`), which it may reallocate through `preparemarks1` (`prep_satisfies`), and its
argument struct `nv_iasg_arg`.

`isautom_satisfies`: after `preparemarks1(n)`, `isautom_sg` stores `isautom_sg_core`'s
arguments into `nv_iasg_arg` (`nv_sg_e0` for a graph without edges, `wp_e0FixI`), calls it
(`wp_tail`, through `IsautomSgCore.funSpec`: `pre_core`, `post_core`), stores the final counter
back into `vmark1_val` and returns the result. Its precondition asks, besides the graph, `perm`
and the marks, for `nv_iasg_arg` writable (`IaPerm`), `nv_sg_e0` holding an `int`, the graph's
blocks pairwise distinct and apart from both structs, and the marks array apart from both.
-/

namespace NautyVerified.Proofs.Sparse.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Program
open NautyVerified.Proofs.Sparse
open Hex.GraphIso.Nauty.Sparse (Graph RowOk Image isautom_rows)
open NautyVerified.Sparse.IsautomSgCore (Par St)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

local notation "NI" => Block.nvIasgArg
local notation "NE0" => Refine.Block.nvSgE0

variable {xi : ExternalCalls}

/-- The graph's blocks. -/
abbrev GraphZ (bsg bv bd be bp z : block) : Prop := z = bsg ∨ z = bv ∨ z = bd ∨ z = be ∨ z = bp

/-- The specification of `isautom_sg`. -/
def isautomSpec {n : Nat} (G : Hex.SparseGraph n) (bsg : block) (sofs : ptrofs) (bv : block)
    (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs) (bp : block) (pofs : ptrofs)
    (perm : Array Nat) (M cap : Nat) (b : block) (st : Nat) (marks : Nat → Int) : FunSpec where
  pre args m := args = [.Vptr bsg sofs, .Vptr bp pofs, .Vint (ir 0), .Vint (ir M), .Vint (ir n)] ∧
    SparseGraphAt m bsg sofs G bv vo bd dofs be eo ∧
    ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n ∧ (∀ x, x < n → perm[x]! < n) ∧
    MarksAt m cap b st marks ∧ 0 < n ∧ n < 2147483648 ∧
    (∀ z, GraphZ bsg bv bd be bp z → Mem.valid_block m z ∧
      z ≠ Block.vmark1 ∧ z ≠ Block.vmark1Sz ∧ z ≠ Block.vmark1Val ∧ (0 < cap → z ≠ b)) ∧
    4 * G.neighbors.size < 2 ^ 62 ∧ IaPerm m ∧ Bestcell.E0Int m ∧
    [bsg, bv, bd, be, bp].Pairwise (· ≠ ·) ∧
    (∀ z, GraphZ bsg bv bd be bp z → z ≠ NI ∧ z ≠ NE0) ∧ (0 < cap → b ≠ NI ∧ b ≠ NE0)
  post _ m t v m' := t = E0 ∧
    v = .Vint (ir (if Hex.GraphIso.Nauty.Sparse.isautom (Graph.ofGraph G) perm then 1 else 0)) ∧
    ∃ cap' b' st' marks', MarksAt m' cap' b' st' marks' ∧ n ≤ cap' ∧
      ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m b') ∧
      Unch m m' (fun z => MarksS m cap b b' z ∨ z = NI) ∧
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧ IaPerm m'

def entryTemps (bsg : block) (sofs : ptrofs) (bp : block) (pofs : ptrofs) (M n : Nat) : temp_env :=
  PTree.set id.n (.Vint (ir n)) (PTree.set id.m (.Vint (ir M))
    (PTree.set id.digraph (.Vint (ir 0)) (PTree.set id.p (.Vptr bp pofs)
      (PTree.set id.g (.Vptr bsg sofs) (create_undef_temps F.fn_temps)))))

/-! ## Rows -/

theorem rowOk_iff {n : Nat} (G : Hex.SparseGraph n) (perm : Array Nat) {c : Nat} (hc : c < n)
    (hP : perm[c]! < n)
    (hdeg : (Graph.ofGraph G).degree perm[c]! = (Graph.ofGraph G).degree c) :
    RowOk (Graph.ofGraph G) perm c ↔
      ∀ j < (Graph.ofGraph G).degree c, ∃ j' < (Graph.ofGraph G).degree c,
        perm[(Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[c]! + j')]! =
          (Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[perm[c]!]! + j) := by
  have h1 := offsets_le G (Nat.le_succ c) hc
  have h2 := offsets_le G (Nat.le_succ perm[c]!) hP
  have hd1 : (Graph.ofGraph G).degree c =
      (Graph.ofGraph G).offsets[c + 1]! - (Graph.ofGraph G).offsets[c]! := rfl
  have hd2 : (Graph.ofGraph G).degree perm[c]! =
      (Graph.ofGraph G).offsets[perm[c]! + 1]! - (Graph.ofGraph G).offsets[perm[c]!]! := rfl
  constructor
  · rintro ⟨-, hrow⟩ j hj
    obtain ⟨e, he1, he2, he⟩ := hrow ((Graph.ofGraph G).offsets[perm[c]!]! + j) (by omega) (by omega)
    exact ⟨e - (Graph.ofGraph G).offsets[c]!, by omega, by rw [Nat.add_sub_cancel' he1]; exact he⟩
  · intro h
    refine ⟨hdeg, fun e he1 he2 => ?_⟩
    obtain ⟨j', hj', he⟩ := h (e - (Graph.ofGraph G).offsets[perm[c]!]!) (by omega)
    rw [Nat.add_sub_cancel' he1] at he
    exact ⟨_, by omega, by omega, he⟩

/-! ## The pieces of the body -/

/-- `nv_iasg_arg.f`. -/
abbrev iaF (fld : ident) (ty : type) : expr :=
  .Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) fld ty

/-- Where `isautom_sg_core` reads `e`: `nv_sg_e0` for a graph without edges. -/
def eB (be : block) (k : Nat) : block := if k = 0 then NE0 else be
def eO (eo : ptrofs) (k : Nat) : ptrofs := if k = 0 then Ptrofs.zero else eo
def eL (k : Nat) : Nat := if k = 0 then 1 else k

/-- `if (nv_iasg_arg.elen == 0) { nv_iasg_arg.e = nv_sg_e0; nv_iasg_arg.elen = 1; }` -/
abbrev e0FixI : statement :=
  .Sifthenelse (.Ebinop .Oeq (iaF sparse.id.elen tulong) (ci 0 tint) tint)
    (.Ssequence
      (.Ssequence .Sskip (.Sassign (iaF sparse.id.e (tptr tint)) (.Evar sparse.id.«nausparse:nv_sg_e0» (tarray tint 1))))
      (.Ssequence .Sskip (.Sassign (iaF sparse.id.elen tulong) (ci 1 tint))))
    .Sskip

/-- The `nv_sg_e0` fix, on the four fields stored before it. -/
theorem wp_e0FixI {Q : Logic.Post} {le : temp_env} {m : mem} {bv : block} {vo : ptrofs} {bd : block}
    {dofs : ptrofs} {be : block} {eo : ptrofs} {nde : Nat}
    (hf : IFieldsAt m [(64, .Mint64, .Vlong (lr nde)), (16, .Mint64, .Vptr be eo),
      (8, .Mint64, .Vptr bd dofs), (0, .Mint64, .Vptr bv vo)]) (hc : IaPerm m) (hnde : nde < 2 ^ 63)
    (hQ : ∀ m', IFieldsAt m' [(64, .Mint64, .Vlong (lr (eL nde))), (16, .Mint64, .Vptr (eB be nde) (eO eo nde)),
        (8, .Mint64, .Vptr bd dofs), (0, .Mint64, .Vptr bv vo)] →
      IaPerm m' → Unch m m' (· = NI) → Alloc.KeepA m m' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal E0 empty_env le m') :
    Wp xi sge F e0FixI Q empty_env le m := by
  have hl := hf (64, .Mint64, .Vlong (lr nde)) (by simp)
  apply wp_if_eval
  rw [Exec.evalExpr, eval_if field_elen (by decide) rfl hl]
  simp only [Exec.evalExpr, typeof, cop]
  have heq := Sparse.Prep.eq_lr (a := nde) (b := 0) hnde (by decide)
  simp only [Int.natCast_zero] at heq
  rw [show Lib.Integers.Int.repr (zOfInt 0) = ir 0 from rfl, cast_int_long_ir (by unfold InInt; omega), heq]
  by_cases h0 : nde = 0
  · subst h0
    simp only [decide_true, ite_true]
    wp_step
    refine wp_setFieldI (v := .Vptr NE0 Ptrofs.zero) field_e (by decide) rfl ?_ rfl
      (hc.access (by decide) (by decide)) ?_
    · simp only [Exec.evalExpr, Exec.lvalOfVar,
        show PTree.get sparse.id.«nausparse:nv_sg_e0» (empty_env : env) = none from rfl,
        Refine.find_nvSgE0, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
    intro m1 hst1
    simp only [E0_append]
    have hc1 := hc.store hst1
    refine wp_setFieldI (v := .Vint (ir 1)) (v' := .Vlong (lr 1)) field_elen (by decide) rfl rfl rfl
      (hc1.access (by decide) (by decide)) ?_
    intro m2 hst2
    have hff : IFieldsAt m [(8, .Mint64, .Vptr bd dofs), (0, .Mint64, .Vptr bv vo)] :=
      fun x hx => hf x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
    have f1 := hff.store hst1 rfl (by rfl)
    refine hQ m2 (f1.store hst2 rfl (by rfl)) (hc1.store hst2)
      ((Unch.store hst1 (S := (· = NI)) rfl).trans (Unch.store hst2 (S := (· = NI)) rfl))
      ((Alloc.KeepA.store hst1 (by rw [intOfZ_zOfInt]; omega)).trans
        (Alloc.KeepA.store hst2 (by rw [intOfZ_zOfInt]; omega)))
      (fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst2 _ (Mem.store_valid_block_1 _ _ _ _ _ _ hst1 _ h))
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    apply wp_skip
    refine hQ m (fun x hx => ?_) hc (Unch.refl _ _) (Alloc.KeepA.refl _) (fun _ h => h)
    simp only [eL, eB, eO, h0, ite_false] at hx
    exact hf x hx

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

theorem cast_is {x : Lib.Integers.int} {m : mem} :
    Cfrontend.Cop.sem_cast (.Vint x) tint tshort m =
      some (.Vint (Lib.Integers.Int.sign_ext (zOfInt 16) x)) := rfl

theorem cast_ss {x : Lib.Integers.int} {m : mem} :
    Cfrontend.Cop.sem_cast (.Vint x) tshort tshort m =
      some (.Vint (Lib.Integers.Int.sign_ext (zOfInt 16) x)) := rfl

/-- The call and what follows it. -/
abbrev tail : statement :=
  .Ssequence
    (.Ssequence
      (.Ssequence .Sskip
        (.Scall (some (idOf 703)) (.Evar sparse.id.isautom_sg_core (tfun [tptr iasgTy] tlong))
          [.Eaddrof (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) (tptr iasgTy)]))
      (.Sset sparse.id.r (.Etempvar (idOf 703) tlong)))
    (.Ssequence
      (.Ssequence .Sskip
        (.Sassign (.Evar sparse.id.«nausparse:vmark1_val» tshort) (.Ecast (iaF sparse.id.«val» tint) tshort)))
      (.Ssequence .Sskip (.Sreturn (some (.Ecast (.Etempvar sparse.id.r tlong) tint)))))

set_option maxRecDepth 100000 in
/-- `r = isautom_sg_core(&nv_iasg_arg); vmark1_val = (short)nv_iasg_arg.val; return (boolean)r;` -/
theorem wp_tail {Q : Logic.Post} {le : temp_env} {m : mem} {n : Nat} {G : Hex.SparseGraph n}
    {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat}
    {ev : Nat → Lib.Integers.int} {bp : block} {pofs : ptrofs} {perm : Array Nat} {bm : block}
    {cap st : Nat} {marks : Nat → Int}
    (hS : Satisfies xi sge (.Internal sparse.fn.isautom_sg_core) (Sparse.IsautomSgCore.funSpec sge))
    (hf : IFieldsAt m (iaFields bv vo bd dofs be eo elen bp pofs bm cap n st)) (hia : IaPerm m)
    (hdist : [NI, bv, bd, be, bp, bm].Pairwise (· ≠ ·))
    (hn0 : 0 < n) (hnlt : n < 2147483648) (hnc : n ≤ cap) (hcap : cap < 2147483648)
    (hsz : G.neighbors.size ≤ elen) (he0 : 0 < elen) (hel : elen < 2 ^ 61)
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hps : ∀ x < n, perm[x]! < n)
    (hv : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals G) n)
    (hd : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals G) n)
    (he : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (fun j => .Vint (ev j)) elen)
    (hp : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n)
    (hm : ArrayAt m .Mint16signed bm 0 (markVals marks) cap)
    (hst1 : 1 ≤ st) (hst : st ≤ 32000) (hb : ∀ i < cap, 0 ≤ marks i ∧ marks i ≤ st)
    (hW : Mem.valid_access m .Mint16signed Block.vmark1Val (zOfInt 0) .Writable)
    (hbV : bm ≠ Block.vmark1Val)
    (hQ : ∀ m' (s' : St), Sparse.IsautomSgCore.Fresh s' → 1 ≤ s'.val →
      ArrayAt m' .Mint16signed bm 0 (markVals fun i => (s'.mark i : Int)) cap →
      Mem.load .Mint16signed m' Block.vmark1Val (zOfInt 0) = some (.Vint (ir s'.val)) →
      Mem.valid_access m' .Mint16signed Block.vmark1Val (zOfInt 0) .Writable →
      Unch m m' (fun z => z = bm ∨ z = NI ∨ z = Block.vmark1Val) → Alloc.KeepA m m' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Q.ret E0 (.Vint (ir (if Hex.GraphIso.Nauty.Sparse.isautom (Graph.ofGraph G) perm then 1 else 0))) m') :
    Wp xi sge F tail Q empty_env le m := by
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.iasgCore Ptrofs.zero) (targs := [tptr iasgTy])
    (tres := tlong) (cc := cc_default) _ _ hS rfl ?_ ?_ ?_ rfl
    (pre_core hf hia hdist hn0 hnlt hnc hcap hsz he0 hel hev hps hv hd he hp hm) ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get sparse.id.isautom_sg_core (empty_env : env) = none from rfl,
      find_iasgCore, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_iasgArg, typeof]
    rfl
  · simp [Genv.find_funct, funct_iasgCore]
  rintro t v m1 ⟨rfl, hcert⟩
  obtain ⟨rfl, s', hfr, hpos, hM', hval, hu, hk, hvd⟩ := post_core hf hia hn0 hnlt hnc hcap hsz he0 hel
    hev hps hv hd he hp hm hst1 hst hb hcert
  simp only [set_opttemp, seqPost, Logic.Post.after, E0_append]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  wp_step; wp_step
  have hse := Search.sign_ext16_ir (a := s'.val) hfr.1 (by have := hfr.2.1; omega)
  have hW1 : Mem.valid_access m1 .Mint16signed Block.vmark1Val (zOfInt 0) .Writable :=
    hu.access _ _ _ _ (fun h => h.elim (fun h => hbV h.symm) (fun h => absurd h (by decide))) hW
  obtain ⟨m2, hst⟩ := Mem.valid_access_store _ _ _ _ (.Vint (ir s'.val)) hW1
  have hce : ∀ le', Exec.evalExpr sge empty_env le' m1 (.Ecast (iaF sparse.id.«val» tint) tshort) =
      some (.Vint (ir s'.val)) := fun le' => by
    rw [Exec.evalExpr, eval_if (ty := tint) field_val (by decide) rfl hval]
    simp only [typeof, cast_is, hse]
  apply wp_skip
  apply wp_assign_eval
  simp only [hce, Exec.evalLvalue, Exec.lvalOfVar,
    show PTree.get sparse.id.«nausparse:vmark1_val» (empty_env : env) = none from rfl, find_vmark1Val,
    typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev, cast_is, cast_ss, hse,
    show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hst]
  simp only [E0_append]
  wp_step; wp_step
  apply wp_return_some_eval
  simp only [Exec.evalExpr, temps_gss, typeof, cop, sparse.fn.isautom_sg.fn_return_eq, free_empty, cast_li]
  have e : ∀ c : Bool, Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned (lr (if c = true then 1 else 0))) =
      ir (if c = true then 1 else 0) := by
    intro c; cases c
    · exact repr_unsigned_lr (c := 0) (by decide)
    · exact repr_unsigned_lr (c := 1) (by decide)
  rw [e]
  refine hQ m2 s' hfr hpos (hM'.unch (Unch.store hst rfl) (fun e => hbV e.symm)) ?_
    (Mem.store_valid_access_1 _ _ _ _ _ _ hst _ _ _ _ hW1)
    ((hu.mono fun z h => h.elim .inl fun h => .inr (.inl h)).trans
      ((Unch.store hst (S := (· = Block.vmark1Val)) rfl).mono fun z h => .inr (.inr h)))
    (hk.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)))
    (fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ (hvd z h))
  rw [Mem.load_store_same _ _ _ _ _ _ hst]
  exact congrArg some (congrArg Vint hse)

/-! ## The whole function -/

theorem type_preparemarks1 :
    type_of_fundef (.Internal sparse.fn.«nausparse:preparemarks1») = tfun [tulong] .Tvoid := rfl

theorem isautom_satisfies {n : Nat} (G : Hex.SparseGraph n) (bsg : block) (sofs : ptrofs) (bv : block)
    (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs) (bp : block) (pofs : ptrofs)
    (perm : Array Nat) (M cap : Nat) (b : block) (st : Nat) (marks : Nat → Int) :
    Satisfies xi sge (.Internal F)
      (isautomSpec G bsg sofs bv vo bd dofs be eo bp pofs perm M cap b st marks) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = entryTemps bsg sofs bp pofs M n ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, entryTemps bsg sofs bp pofs M n, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hgr, hparr, hps, hM, hn0, hn31, hsep, hGo, hia, he0, hdist, hgsep, hbsep⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [sparse.fn.isautom_sg.fn_body_eq, body_eq]
    let le0 := entryTemps bsg sofs bp pofs M n
    have hg0 : PTree.get id.g le0 = some (.Vptr bsg sofs) := by
      simp (config := {decide := true}) only [le0, entryTemps, temps_gso, temps_gss]
    have hn1 : PTree.get id.n le0 = some (.Vint (ir n)) := by
      simp (config := {decide := true}) only [le0, entryTemps, temps_gso, temps_gss]
    have hp0 : PTree.get id.p le0 = some (.Vptr bp pofs) := by
      simp (config := {decide := true}) only [le0, entryTemps, temps_gso, temps_gss]
    have hdg0 : PTree.get id.digraph le0 = some (.Vint (ir 0)) := by
      simp (config := {decide := true}) only [le0, entryTemps, temps_gso, temps_gss]
    wp_step; wp_step; wp_step
    refine wp_call (vf := .Vptr Block.preparemarks1 Ptrofs.zero) (targs := [tulong]) (tres := .Tvoid)
      (cc := Common.AST.cc_default) _ (prepSpec n cap b st marks) (prep_satisfies _ _ _ _ _) rfl
      (by simp only [Exec.evalExpr, Exec.lvalOfVar,
        show PTree.get sparse.id.«nausparse:preparemarks1» (empty_env : env) = none from rfl,
        find_preparemarks1, Exec.derefLoc, Cfrontend.Ctypes.access_mode])
      (by simp only [Exec.evalExprlist, Exec.evalExpr,
            show PTree.get id.n (entryTemps bsg sofs bp pofs M n) = some (.Vint (ir n)) from hn1, typeof, cop,
            cast_int_long_ir (a := n) ⟨by omega, by omega⟩])
      (by simp [Common.Globalenvs.Genv.find_funct, funct_preparemarks1]) type_preparemarks1
      ⟨rfl, hM, hn31⟩ ?_
    rintro t - m1 ⟨rfl, cap1, b1, st1, marks1, hM1, hnc1, hor, hu1, hg1⟩
    simp only [set_opttemp, seqPost, Logic.Post.after, E0_append]
    have hcap1 : 0 < cap1 := by omega
    have nS : ∀ z, GraphZ bsg bv bd be bp z → ¬ MarksS m cap b b1 z := by
      intro z hz h
      obtain ⟨hv, h1, h2, h3, h4⟩ := hsep z hz
      rcases h with h | h | h | ⟨hc, h⟩ | ⟨hnv, h⟩
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 hc h
      · exact hnv (h ▸ hv)
    have nG : ∀ z, Mem.valid_block m z → z ∉ [Block.vmark1, Block.vmark1Sz, Block.vmark1Val] →
        (0 < cap → b ≠ z) → ¬ MarksS m cap b b1 z := by
      intro z hv hg hb h
      rcases h with h | h | h | ⟨hc, h⟩ | ⟨hnv, h⟩
      · exact hg (by simp [h])
      · exact hg (by simp [h])
      · exact hg (by simp [h])
      · exact hb hc h.symm
      · exact hnv (h ▸ hv)
    have hNI1 : ¬ MarksS m cap b b1 NI :=
      nG _ hia.valid (by decide) fun hc e => (hbsep hc).1 e
    have hNE1 : ¬ MarksS m cap b b1 NE0 :=
      nG _ he0.valid (by decide) fun hc e => (hbsep hc).2 e
    have hgr1 := hgr.unch hu1 (nS _ (.inl rfl)) (nS _ (.inr (.inl rfl))) (nS _ (.inr (.inr (.inl rfl))))
      (nS _ (.inr (.inr (.inr (.inl rfl)))))
    have hparr1 := hparr.unch hu1 (nS _ (.inr (.inr (.inr (.inr rfl)))))
    have hia1 := hia.unch hu1 hNI1
    have he01 := he0.unch hu1 hNE1
    have hb1 : ∀ z, GraphZ bsg bv bd be bp z → b1 ≠ z := by
      intro z hz e
      rcases hor with ⟨rfl, rfl⟩ | hnv
      · exact (hsep z hz).2.2.2.2 hcap1 e.symm
      · exact hnv (e ▸ (hsep z hz).1)
    have hb1N : b1 ≠ NI ∧ b1 ≠ NE0 := by
      rcases hor with ⟨rfl, rfl⟩ | hnv
      · exact hbsep hcap1
      · exact ⟨fun e => hnv (e ▸ hia.valid), fun e => hnv (e ▸ he0.valid)⟩
    have hbsgN : bsg ≠ NI := (hgsep bsg (.inl rfl)).1
    -- `SG_VDE` into the struct
    wp_step
    refine wp_loop (I := fun _ t e' le' m' => t = E0 ∧ e' = empty_env ∧ le' = le0 ∧ m' = m1)
      (J := fun _ t e' le' m' => t = E0 ∧ e' = empty_env ∧ le' = le0 ∧
        IFieldsAt m' [(16, .Mint64, .Vptr be eo), (8, .Mint64, .Vptr bd dofs), (0, .Mint64, .Vptr bv vo)] ∧
        IaPerm m' ∧ Unch m1 m' (· = NI) ∧ Alloc.KeepA m1 m' ∧
        (∀ z, Mem.valid_block m1 z → Mem.valid_block m' z)) ?_ ?_ (n := 0) ⟨rfl, rfl, rfl, rfl⟩
    · rintro - t e' le' m' ⟨rfl, rfl, rfl, hm'⟩
      subst m'
      have hf0 : IFieldsAt m1 [] := fun _ h => absurd h List.not_mem_nil
      refine wp_setFieldIAcc hf0 hia1 (Unch.refl _ _) (Alloc.KeepA.refl _) (fun _ h => h) field_v rfl
        (eval_sgField hg0 (lval_v _ _) rfl hgr1.v) rfl rfl (by decide) (by decide) (by rfl) ?_
      intro ma hfa hca hua hka hva
      refine wp_setFieldIAcc hfa hca hua hka hva field_d rfl
        (eval_sgField hg0 (lval_d _ _) rfl (by rw [hua.load _ _ _ hbsgN]; exact hgr1.d)) rfl rfl
        (by decide) (by decide) (by rfl) ?_
      intro mb hfb hcb hub hkb hvb
      refine wp_setFieldI field_e (by decide) rfl
        (eval_sgField hg0 (lval_e _ _) rfl (by rw [hub.load _ _ _ hbsgN]; exact hgr1.e)) rfl
        (hcb.access (by decide) (by decide)) ?_
      intro mc hst
      exact ⟨by simp, rfl, rfl, hfb.store hst rfl (by rfl), hcb.store hst, hub.trans (Unch.store hst rfl),
        hkb.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)),
        fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ (hvb z h)⟩
    rintro - t e' le' m3 ⟨rfl, rfl, rfl, hf3, hc3, hu3, hk3, hv3⟩
    wp_step; wp_step
    apply wp_break
    simp only [E0_append]
    -- `elen` and the `nv_sg_e0` fix
    refine wp_setFieldIAcc hf3 hc3 hu3 hk3 hv3 field_elen rfl
      (eval_sgField hg0 (lval_nde _ _) rfl (by rw [hu3.load _ _ _ hbsgN]; exact hgr1.nde)) rfl rfl
      (by decide) (by decide) (by rfl) ?_
    intro m5 hf5 hc5 hu5 hk5 hv5
    have hnde : G.neighbors.size < 2 ^ 61 := by omega
    wp_step; wp_step; wp_step
    refine wp_e0FixI (nde := G.neighbors.size) hf5 hc5 (by omega) ?_
    intro m6 hf6 hc6 hu6 hk6 hv6
    simp only [seqPost, Logic.Post.after, E0_append]
    have hu56 := hu5.trans hu6
    have hk56 := hk5.trans hk6
    have hv56 : ∀ z, Mem.valid_block m1 z → Mem.valid_block m6 z := fun z h => hv6 _ (hv5 _ h)
    -- the other fields
    refine wp_setFieldIAcc hf6 hc6 hu56 hk56 hv56 field_p rfl (by simp only [Exec.evalExpr]; exact hp0)
      rfl rfl (by decide) (by decide) (by rfl) ?_
    intro m7 hf7 hc7 hu7 hk7 hv7
    refine wp_setFieldIAcc hf7 hc7 hu7 hk7 hv7 field_mark rfl
      (Sparse.Prep.eval_ptr ((hu7.load _ _ _ (by decide)).trans (hM1.dyn.ptr hcap1))) rfl rfl
      (by decide) (by decide) (by rfl) ?_
    intro m8 hf8 hc8 hu8 hk8 hv8
    refine wp_setFieldIAcc hf8 hc8 hu8 hk8 hv8 field_marksz rfl
      (eval_sz ((hu8.load _ _ _ (by decide)).trans hM1.dyn.capLd)) rfl rfl
      (by decide) (by decide) (by rfl) ?_
    intro m9 hf9 hc9 hu9 hk9 hv9
    refine wp_setFieldIAcc hf9 hc9 hu9 hk9 hv9 field_digraph rfl (by simp only [Exec.evalExpr]; exact hdg0)
      rfl rfl (by decide) (by decide) (by rfl) ?_
    intro m10 hf10 hc10 hu10 hk10 hv10
    refine wp_setFieldIAcc hf10 hc10 hu10 hk10 hv10 field_n rfl (by simp only [Exec.evalExpr]; exact hn1)
      rfl rfl (by decide) (by decide) (by rfl) ?_
    intro m11 hf11 hc11 hu11 hk11 hv11
    refine wp_setFieldIAcc hf11 hc11 hu11 hk11 hv11 field_val rfl
      (eval_val ((hu11.load _ _ _ (by decide)).trans hM1.valLd)) rfl rfl
      (by decide) (by decide) (by rfl) ?_
    intro m12 hf12 hc12 hu12 hk12 hv12
    have hfI : IFieldsAt m12 (iaFields bv vo bd dofs (eB be G.neighbors.size) (eO eo G.neighbors.size)
        (eL G.neighbors.size) bp pofs b1 cap1 n st1) := by
      intro x hx
      apply hf12
      simp only [iaFields, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> rfl
    have nI : ∀ z, GraphZ bsg bv bd be bp z → ¬ z = NI := fun z hz => (hgsep z hz).1
    have hva12 := hgr1.varr.unch hu12 (nI _ (.inr (.inl rfl)))
    have hd12 := hgr1.darr.unch hu12 (nI _ (.inr (.inr (.inl rfl))))
    have hp12 := hparr1.unch hu12 (nI _ (.inr (.inr (.inr (.inr rfl)))))
    have hm12 := hM1.arr.unch hu12 hb1N.1
    obtain ⟨x0, hx0⟩ := he01
    have hx12 := hx0.unch hu12 (by decide)
    let ev : Nat → Lib.Integers.int := if G.neighbors.size = 0 then fun _ => x0
      else fun j => ir ((Graph.ofGraph G).neighbor j : Int)
    have he12 : ArrayAt m12 .Mint32 (eB be G.neighbors.size) (intOfZ (Ptrofs.unsigned (eO eo G.neighbors.size)))
        (fun j => .Vint (ev j)) (eL G.neighbors.size) := by
      by_cases h0 : G.neighbors.size = 0
      · simp only [eB, eO, eL, ev, h0, ite_true]
        rw [Refine.unsigned_zero_int]; exact hx12
      · simp only [eB, eO, eL, ev, h0, ite_false]
        exact hgr1.earr.unch hu12 (nI _ (.inr (.inr (.inr (.inl rfl)))))
    have hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int) := by
      intro j hj
      simp only [ev, if_neg (show ¬ G.neighbors.size = 0 by omega)]
    have hsz : G.neighbors.size ≤ eL G.neighbors.size := by unfold eL; split <;> omega
    have hel0 : 0 < eL G.neighbors.size := by unfold eL; split <;> omega
    have hel : eL G.neighbors.size < 2 ^ 61 := by unfold eL; split <;> omega
    have hE : ∀ z, (z = bv ∨ z = bd ∨ z = bp ∨ z = NI ∨ z = b1) → eB be G.neighbors.size ≠ z := by
      intro z hz e
      unfold eB at e
      split at e
      · rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact (hgsep _ (.inr (.inl rfl))).2 e.symm
        · exact (hgsep _ (.inr (.inr (.inl rfl)))).2 e.symm
        · exact (hgsep _ (.inr (.inr (.inr (.inr rfl))))).2 e.symm
        · exact absurd e (by decide)
        · exact hb1N.2 e.symm
      · have hd' := hdist
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true, ne_eq, false_implies, implies_true] at hd'
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hd'.2.1.2.1 e.symm
        · exact hd'.2.2.1.1 e.symm
        · exact hd'.2.2.2 e
        · exact nI _ (.inr (.inr (.inr (.inl rfl)))) e
        · exact hb1 _ (.inr (.inr (.inr (.inl rfl)))) e.symm
    have hdi : [NI, bv, bd, eB be G.neighbors.size, bp, b1].Pairwise (· ≠ ·) := by
      have hd' := hdist
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, ne_eq, false_implies, implies_true] at hd' ⊢
      refine ⟨⟨fun e => nI _ (.inr (.inl rfl)) e.symm, fun e => nI _ (.inr (.inr (.inl rfl))) e.symm,
          fun e => hE NI (.inr (.inr (.inr (.inl rfl)))) e.symm,
          fun e => nI _ (.inr (.inr (.inr (.inr rfl)))) e.symm, fun e => hb1N.1 e.symm⟩,
        ⟨hd'.2.1.1, fun e => hE bv (.inl rfl) e.symm, hd'.2.1.2.2, fun e => hb1 _ (.inr (.inl rfl)) e.symm⟩,
        ⟨fun e => hE bd (.inr (.inl rfl)) e.symm, hd'.2.2.1.2, fun e => hb1 _ (.inr (.inr (.inl rfl))) e.symm⟩,
        ⟨hE bp (.inr (.inr (.inl rfl))), hE b1 (.inr (.inr (.inr (.inr rfl))))⟩,
        fun e => hb1 _ (.inr (.inr (.inr (.inr rfl)))) e.symm⟩
    refine wp_tail (ev := ev) NautyVerified.Proofs.IsautomSgCore.isautomSgCore_satisfies hfI hc12 hdi hn0
      hn31 hnc1 hM1.dyn.capLt hsz hel0 hel hev hps hva12 hd12 he12 hp12 hm12 hM1.val1 hM1.val32
      hM1.bounds (hu12.access _ _ _ _ (by decide) hM1.valW) (hM1.bval hcap1) ?_
    intro m' s' hfr hpos hM' hval hW' hu' hk' hvd'
    have hU : Unch m1 m' (fun z => z = b1 ∨ z = NI ∨ z = Block.vmark1Val) :=
      (hu12.mono fun z h => .inr (.inl h)).trans hu'
    refine ⟨by simp, rfl, cap1, b1, s'.val.toNat, fun i => (s'.mark i : Int), ?_, hnc1, hor, ?_,
      fun z h => hvd' _ (hv12 _ (hg1 _ h)), fun o ho => (hk' NI).perm o _ (hc12 o ho)⟩
    · exact { dyn := hM1.dyn.keep hU
                (by rintro (h | h | h)
                    · exact (hM1.dyn.bne hcap1).2 h.symm
                    · exact absurd h (by decide)
                    · exact absurd h (by decide))
                (by rintro (h | h | h)
                    · exact (hM1.dyn.bne hcap1).1 h.symm
                    · exact absurd h (by decide)
                    · exact absurd h (by decide))
                (fun _ => (hk12.trans hk') b1)
              valLd := by rw [show ((s'.val.toNat : Nat) : Int) = s'.val by omega]; exact hval
              valW := hW'
              val1 := by omega
              val32 := by have := hfr.2.1; omega
              arr := hM'
              bounds := fun i _ => ⟨by omega, by have := hfr.2.2 i; omega⟩
              bval := hM1.bval }
    · refine (hu1.mono fun z h => .inl h).trans (hU.mono fun z hz => ?_)
      rcases hz with rfl | rfl | rfl
      · rcases hor with ⟨rfl, rfl⟩ | hnv
        · exact .inl (.inr (.inr (.inr (.inl ⟨by omega, rfl⟩))))
        · exact .inl (.inr (.inr (.inr (.inr ⟨hnv, rfl⟩))))
      · exact .inr rfl
      · exact .inl (.inr (.inr (.inl rfl)))

end NautyVerified.Proofs.Sparse.Isautom
