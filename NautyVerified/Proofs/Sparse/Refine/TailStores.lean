import NautyVerified.Proofs.Sparse.Refine.ArgStore
import NautyVerified.Proofs.Sparse.Refine.Access

/-!
# `refine_sg`'s stores of the arguments into `nv_sg_arg`

`wp_tailStores`: the 23 stores at the start of `tail` (the twelve pointers, the
three `size_t` fields, `longcode`, the four `int` scalars, and `numcells` and the
two mark stamps in the struct's written tail) leave `sgFields` in the struct,
together with `init`, which the distance pass stored. They change only the
struct's block and keep `SgArgOk`.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

local notation "N" => Block.nvSgArg

set_option maxRecDepth 100000 in
kernel_rfl field_lab : Exec.lvalOfField sge sgArgTy id.«lab» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 0), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_ptn : Exec.lvalOfField sge sgArgTy id.«ptn» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 8), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_active : Exec.lvalOfField sge sgArgTy id.«active» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 16), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_v : Exec.lvalOfField sge sgArgTy id.«v» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 24), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_d : Exec.lvalOfField sge sgArgTy id.«d» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 32), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_e : Exec.lvalOfField sge sgArgTy id.«e» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 40), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_cst : Exec.lvalOfField sge sgArgTy id.«cst» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 48), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_act : Exec.lvalOfField sge sgArgTy id.«act» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 56), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_hits : Exec.lvalOfField sge sgArgTy id.«hits» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 64), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_hcl : Exec.lvalOfField sge sgArgTy id.«hcl» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 72), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_vm1 : Exec.lvalOfField sge sgArgTy id.«vm1» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 80), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_vm2 : Exec.lvalOfField sge sgArgTy id.«vm2» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 88), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_vm1sz : Exec.lvalOfField sge sgArgTy id.«vm1sz» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 96), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_vm2sz : Exec.lvalOfField sge sgArgTy id.«vm2sz» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 104), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_elen : Exec.lvalOfField sge sgArgTy id.«elen» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 112), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_longcode : Exec.lvalOfField sge sgArgTy id.«longcode» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 120), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_level : Exec.lvalOfField sge sgArgTy id.«level» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 128), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_n : Exec.lvalOfField sge sgArgTy id.«n» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 132), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_m : Exec.lvalOfField sge sgArgTy id.«m» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 136), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_nactive : Exec.lvalOfField sge sgArgTy id.«nactive» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 140), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_numcells : Exec.lvalOfField sge sgArgTy id.«numcells» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 148), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_mv1 : Exec.lvalOfField sge sgArgTy id.«mv1» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 152), .Full)
set_option maxRecDepth 100000 in
kernel_rfl field_mv2 : Exec.lvalOfField sge sgArgTy id.«mv2» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 156), .Full)

/-- A store of an `int` into the struct's tail, then `rest`, accumulating `SgFieldsAt`. -/
theorem wp_setFieldSAcc32 {Q : Post} {le : temp_env} {m₀ m : mem} {rest : statement}
    {fs : List (Nat × memory_chunk × val)} {fld : ident} {rhs : expr} {o : Nat}
    {x : Lib.Integers.int}
    (hf : SgFieldsAt m fs) (hc : SgArgOk m) (hu : Unch m₀ m (· = N)) (hk : Alloc.KeepA m₀ m)
    (hvd : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m z)
    (hl : FieldOfs fld o)
    (hv : Exec.evalExpr sge empty_env le m rhs = some (.Vint x))
    (hcast : Cfrontend.Cop.sem_cast (.Vint x) (typeof rhs) tint m = some (.Vint x))
    (hhi : o + 4 ≤ 480) (hal : (4 : Int) ∣ (o : Int)) (hd : fs.all (SgApart o .Mint32) = true)
    (hQ : ∀ m', SgFieldsAt m' ((o, .Mint32, .Vint x) :: fs) → SgArgOk m' → Unch m₀ m' (· = N) →
      Alloc.KeepA m₀ m' → (∀ z, Mem.valid_block m₀ z → Mem.valid_block m' z) →
      Wp xi sge sparse.fn.refine_sg rest Q empty_env le m') :
    Wp xi sge sparse.fn.refine_sg
      (.Ssequence (sk (.Sassign (.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld tint) rhs)) rest)
      Q empty_env le m := by
  wp_step
  refine wp_setFieldS hl (by omega) rfl hv hcast (hc.access (by exact hhi) hal) ?_
  intro m' hst
  simp only [seqPost, Post.after, E0_append]
  exact hQ m' (hf.store hst rfl hd) (hc.store32 hst hhi) (hu.trans (Unch.store hst rfl))
    (hk.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)))
    (fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ (hvd z h))

open Hex.GraphIso.Nauty.Sparse (RefineSt)

/-- The fields `refine_sg` stores into `nv_sg_arg`, last first, and `init`. -/
def sgFields {n : Nat} (L : Loc) (G : Hex.SparseGraph n) (t : RefineSt n) (S : Scr)
    (iv : Lib.Integers.int) : List (Nat × memory_chunk × val) :=
  [(156, .Mint32, .Vint (ir S.st2)), (152, .Mint32, .Vint (ir S.st1)),
   (148, .Mint32, .Vint (ir t.numcells)), (140, .Mint32, .Vint (ir t.queue.size)),
   (136, .Mint32, .Vint (ir L.M)), (132, .Mint32, .Vint (ir n)), (128, .Mint32, .Vint (ir L.level)),
   (120, .Mint64, .Vlong (lr t.longcode)), (112, .Mint64, .Vlong (lr G.neighbors.size)),
   (104, .Mint64, .Vlong (lr L.mc2)), (96, .Mint64, .Vlong (lr L.mc1)),
   (88, .Mint64, .Vptr L.mb2 Ptrofs.zero), (80, .Mint64, .Vptr L.mb1 Ptrofs.zero),
   (72, .Mint64, .Vptr L.b4 Ptrofs.zero), (64, .Mint64, .Vptr L.b3 Ptrofs.zero),
   (56, .Mint64, .Vptr L.b2 Ptrofs.zero), (48, .Mint64, .Vptr L.b1 Ptrofs.zero),
   (40, .Mint64, .Vptr L.be L.eo), (32, .Mint64, .Vptr L.bd L.dofs), (24, .Mint64, .Vptr L.bv L.vo),
   (16, .Mint64, .Vptr L.ba L.aofs), (8, .Mint64, .Vptr L.bp L.pofs), (0, .Mint64, .Vptr L.bl L.lofs),
   (144, .Mint32, .Vint iv)]

/-- What follows the stores in `tail`. -/
abbrev afterStores : statement :=
  .Ssequence (sk e0Fix)
    (.Ssequence (.Ssequence (sk (.Sset id.«i» (ci 0 tint))) activeLoop) (.Ssequence callPure copyBack))

theorem wp_tailStores {Q : Post} {le : temp_env} {m : mem} {n : Nat} {L : Loc}
    {G : Hex.SparseGraph n} {t : RefineSt n} {S : Scr} {iv : Lib.Integers.int}
    (hok : Ok n L) (hm : Mem m L G t S) (ht : Tmp le L t) (hsg : SgArgOk m)
    (hinit : Mem.load .Mint32 m N (zOfInt 144) = some (.Vint iv))
    (hQ : ∀ m1, SgFieldsAt m1 (sgFields L G t S iv) → SgArgOk m1 → Unch m m1 (· = N) →
      Alloc.KeepA m m1 → (∀ z, Mem.valid_block m z → Mem.valid_block m1 z) → Wp xi sge sparse.fn.refine_sg afterStores Q empty_env le m1) :
    Wp xi sge sparse.fn.refine_sg tail Q empty_env le m := by
  have hn0 := hok.n0
  have hm' : ∀ {m'}, Unch m m' (· = N) → Mem m' L G t S := fun hu => hm.sgArg hok hu
  have hf0 : SgFieldsAt m [(144, .Mint32, .Vint iv)] := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact hinit
  refine wp_setFieldSAcc hf0 hsg (Unch.refl _ _) (Alloc.KeepA.refl _) (fun _ h => h) field_lab rfl
    (by simp only [Exec.evalExpr, ht.lab]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m1 hf1 hc1 hu1 hk1 hv1
  refine wp_setFieldSAcc hf1 hc1 hu1 hk1 hv1 field_ptn rfl
    (by simp only [Exec.evalExpr, ht.ptn]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m2 hf2 hc2 hu2 hk2 hv2
  refine wp_setFieldSAcc hf2 hc2 hu2 hk2 hv2 field_active rfl
    (by simp only [Exec.evalExpr, ht.active]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m3 hf3 hc3 hu3 hk3 hv3
  refine wp_setFieldSAcc hf3 hc3 hu3 hk3 hv3 field_v rfl
    (by simp only [Exec.evalExpr, ht.v]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m4 hf4 hc4 hu4 hk4 hv4
  refine wp_setFieldSAcc hf4 hc4 hu4 hk4 hv4 field_d rfl
    (by simp only [Exec.evalExpr, ht.d]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m5 hf5 hc5 hu5 hk5 hv5
  refine wp_setFieldSAcc hf5 hc5 hu5 hk5 hv5 field_e rfl
    (by simp only [Exec.evalExpr, ht.e]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m6 hf6 hc6 hu6 hk6 hv6
  refine wp_setFieldSAcc hf6 hc6 hu6 hk6 hv6 field_cst rfl (eval_w1 hok (hm' hu6)) rfl rfl
    (by decide) (by decide) rfl ?_
  intro m7 hf7 hc7 hu7 hk7 hv7
  refine wp_setFieldSAcc hf7 hc7 hu7 hk7 hv7 field_act rfl (eval_w2 hok (hm' hu7)) rfl rfl
    (by decide) (by decide) rfl ?_
  intro m8 hf8 hc8 hu8 hk8 hv8
  refine wp_setFieldSAcc hf8 hc8 hu8 hk8 hv8 field_hits rfl (eval_w3 hok (hm' hu8)) rfl rfl
    (by decide) (by decide) rfl ?_
  intro m9 hf9 hc9 hu9 hk9 hv9
  refine wp_setFieldSAcc hf9 hc9 hu9 hk9 hv9 field_hcl rfl (eval_w4 hok (hm' hu9)) rfl rfl
    (by decide) (by decide) rfl ?_
  intro m10 hf10 hc10 hu10 hk10 hv10
  refine wp_setFieldSAcc hf10 hc10 hu10 hk10 hv10 field_vm1 rfl
    (Sparse.eval_vmark1 ((hm' hu10).k1.dyn.ptr (by have := hok.mc1; omega))) rfl rfl
    (by decide) (by decide) rfl ?_
  intro m11 hf11 hc11 hu11 hk11 hv11
  refine wp_setFieldSAcc hf11 hc11 hu11 hk11 hv11 field_vm2 rfl
    (Marks2.eval_vmark2 ((hm' hu11).k2.dyn.ptr (by have := hok.mc2; omega))) rfl rfl
    (by decide) (by decide) rfl ?_
  intro m12 hf12 hc12 hu12 hk12 hv12
  refine wp_setFieldSAcc hf12 hc12 hu12 hk12 hv12 field_vm1sz rfl
    (Sparse.eval_sz (hm' hu12).k1.dyn.capLd) rfl rfl (by decide) (by decide) rfl ?_
  intro m13 hf13 hc13 hu13 hk13 hv13
  refine wp_setFieldSAcc hf13 hc13 hu13 hk13 hv13 field_vm2sz rfl
    (Marks2.eval_sz (hm' hu13).k2.dyn.capLd) rfl rfl (by decide) (by decide) rfl ?_
  intro m14 hf14 hc14 hu14 hk14 hv14
  refine wp_setFieldSAcc hf14 hc14 hu14 hk14 hv14 field_elen rfl
    (Sparse.eval_sgField ht.g (lval_nde _ _) rfl (hm' hu14).graph.nde) rfl rfl
    (by decide) (by decide) rfl ?_
  intro m15 hf15 hc15 hu15 hk15 hv15
  refine wp_setFieldSAcc hf15 hc15 hu15 hk15 hv15 field_longcode rfl
    (by simp only [Exec.evalExpr, ht.longcode]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m16 hf16 hc16 hu16 hk16 hv16
  refine wp_setFieldSAcc hf16 hc16 hu16 hk16 hv16 field_level rfl
    (by simp only [Exec.evalExpr, ht.level]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m17 hf17 hc17 hu17 hk17 hv17
  refine wp_setFieldSAcc hf17 hc17 hu17 hk17 hv17 field_n rfl
    (by simp only [Exec.evalExpr, ht.n]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m18 hf18 hc18 hu18 hk18 hv18
  refine wp_setFieldSAcc hf18 hc18 hu18 hk18 hv18 field_m rfl
    (by simp only [Exec.evalExpr, ht.m]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m19 hf19 hc19 hu19 hk19 hv19
  refine wp_setFieldSAcc hf19 hc19 hu19 hk19 hv19 field_nactive rfl
    (by simp only [Exec.evalExpr, ht.nactive]; rfl) rfl rfl (by decide) (by decide) rfl ?_
  intro m20 hf20 hc20 hu20 hk20 hv20
  refine wp_setFieldSAcc32 hf20 hc20 hu20 hk20 hv20 field_numcells (eval_nc (hm' hu20) ht) rfl
    (by decide) (by decide) rfl ?_
  intro m21 hf21 hc21 hu21 hk21 hv21
  refine wp_setFieldSAcc32 hf21 hc21 hu21 hk21 hv21 field_mv1
    (Sparse.eval_val (hm' hu21).k1.valLd) rfl (by decide) (by decide) rfl ?_
  intro m22 hf22 hc22 hu22 hk22 hv22
  refine wp_setFieldSAcc32 hf22 hc22 hu22 hk22 hv22 field_mv2
    (Marks2.eval_val (hm' hu22).k2.valLd) rfl (by decide) (by decide) rfl ?_
  intro m23 hf23 hc23 hu23 hk23 hv23
  exact hQ m23 hf23 hc23 hu23 hk23 hv23

end NautyVerified.Proofs.Sparse.Refine
