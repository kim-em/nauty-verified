import NautyVerified.Proofs.Sparse.Bestcell.Globals
import NautyVerified.Proofs.Sparse.Refine.ArgStore

/-!
# `nv_bcsg_arg`, the struct `bestcell_sg` passes to `bestcell_sg_core`

`struct nv_bcsg { size_t *v; int *d,*e,*lab,*ptn,*w1,*w2,*w3,*w4; size_t elen; int level,n; }`
at offsets 0, 8, …, 64, 72, 80, 84 (`field_*`, checked by the kernel). `BFieldsAt m fs`: each
`(o, chunk, v)` of `fs` loads from the struct's block at offset `o`. `wp_setFieldB`: a store
`nv_bcsg_arg.f = rhs;`, which `BcPerm` makes possible, adds to it.
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.Sparse.Refine (SgApart size_chunk_eq)
open NautyVerified.Proofs.Set (sk)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The type of `nv_bcsg_arg`. -/
abbrev bcsgTy : Cfrontend.Ctypes.type := .Tstruct sparse.id.«nv_bcsg» Cfrontend.Ctypes.noattr

local notation "NB" => Refine.Block.nvBcsgArg

/-- The field `f` of `nv_bcsg_arg` at offset `o`. -/
def BFieldOfs (fld : ident) (o : Nat) : Prop :=
  Exec.lvalOfField sge bcsgTy fld (.Vptr NB Ptrofs.zero) = some (NB, Ptrofs.repr (zOfInt o), .Full)

set_option maxRecDepth 100000 in
kernel_rfl field_v_eq : Exec.lvalOfField sge bcsgTy sparse.id.v (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 0), .Full)
theorem field_v : BFieldOfs sparse.id.v 0 := field_v_eq

set_option maxRecDepth 100000 in
kernel_rfl field_d_eq : Exec.lvalOfField sge bcsgTy sparse.id.d (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 8), .Full)
theorem field_d : BFieldOfs sparse.id.d 8 := field_d_eq

set_option maxRecDepth 100000 in
kernel_rfl field_e_eq : Exec.lvalOfField sge bcsgTy sparse.id.e (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 16), .Full)
theorem field_e : BFieldOfs sparse.id.e 16 := field_e_eq

set_option maxRecDepth 100000 in
kernel_rfl field_lab_eq : Exec.lvalOfField sge bcsgTy sparse.id.lab (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 24), .Full)
theorem field_lab : BFieldOfs sparse.id.lab 24 := field_lab_eq

set_option maxRecDepth 100000 in
kernel_rfl field_ptn_eq : Exec.lvalOfField sge bcsgTy sparse.id.ptn (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 32), .Full)
theorem field_ptn : BFieldOfs sparse.id.ptn 32 := field_ptn_eq

set_option maxRecDepth 100000 in
kernel_rfl field_w1_eq : Exec.lvalOfField sge bcsgTy sparse.id.w1 (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 40), .Full)
theorem field_w1 : BFieldOfs sparse.id.w1 40 := field_w1_eq

set_option maxRecDepth 100000 in
kernel_rfl field_w2_eq : Exec.lvalOfField sge bcsgTy sparse.id.w2 (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 48), .Full)
theorem field_w2 : BFieldOfs sparse.id.w2 48 := field_w2_eq

set_option maxRecDepth 100000 in
kernel_rfl field_w3_eq : Exec.lvalOfField sge bcsgTy sparse.id.w3 (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 56), .Full)
theorem field_w3 : BFieldOfs sparse.id.w3 56 := field_w3_eq

set_option maxRecDepth 100000 in
kernel_rfl field_w4_eq : Exec.lvalOfField sge bcsgTy sparse.id.w4 (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 64), .Full)
theorem field_w4 : BFieldOfs sparse.id.w4 64 := field_w4_eq

set_option maxRecDepth 100000 in
kernel_rfl field_elen_eq : Exec.lvalOfField sge bcsgTy sparse.id.elen (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 72), .Full)
theorem field_elen : BFieldOfs sparse.id.elen 72 := field_elen_eq

set_option maxRecDepth 100000 in
kernel_rfl field_level_eq : Exec.lvalOfField sge bcsgTy sparse.id.level (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 80), .Full)
theorem field_level : BFieldOfs sparse.id.level 80 := field_level_eq

set_option maxRecDepth 100000 in
kernel_rfl field_n_eq : Exec.lvalOfField sge bcsgTy sparse.id.n (.Vptr NB Ptrofs.zero) =
  some (NB, Ptrofs.repr (zOfInt 84), .Full)
theorem field_n : BFieldOfs sparse.id.n 84 := field_n_eq


theorem eval_bcsgArg {le : temp_env} {m : mem} :
    Exec.evalExpr sge empty_env le m (.Evar sparse.id.«nausparse:nv_bcsg_arg» bcsgTy) =
      some (.Vptr NB Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, show PTree.get sparse.id.«nausparse:nv_bcsg_arg»
    (empty_env : env) = none from rfl, Refine.find_nvBcsgArg, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode]

theorem lval_bcsgArg {le : temp_env} {m : mem} :
    Exec.evalLvalue sge empty_env le m (.Evar sparse.id.«nausparse:nv_bcsg_arg» bcsgTy) =
      some (NB, Ptrofs.zero, .Full) := by
  simp only [Exec.evalLvalue, Exec.lvalOfVar, show PTree.get sparse.id.«nausparse:nv_bcsg_arg»
    (empty_env : env) = none from rfl, Refine.find_nvBcsgArg]

/-- Each `(o, chunk, v)` of `fs` loads from `nv_bcsg_arg` at offset `o`. -/
def BFieldsAt (m : mem) (fs : List (Nat × memory_chunk × val)) : Prop :=
  ∀ x ∈ fs, Mem.load x.2.1 m NB (zOfInt x.1) = some x.2.2

theorem BFieldsAt.store {m m' : mem} {fs : List (Nat × memory_chunk × val)} {o : Nat}
    {c : memory_chunk} {v : val} (h : BFieldsAt m fs) (hst : Mem.store c m NB (zOfInt o) v = some m')
    (hlr : Val.load_result c v = v) (hd : fs.all (SgApart o c) = true) :
    BFieldsAt m' ((o, c, v) :: fs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rw [Mem.load_store_same _ _ _ _ _ _ hst]; exact congrArg some hlr
  · rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr ?_)]
    · exact h x hx
    have hx' := List.all_eq_true.1 hd x hx
    simp only [SgApart, Bool.or_eq_true, decide_eq_true_eq] at hx'
    rcases hx' with h1 | h1
    · left
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]; omega
    · right
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]; omega

theorem BFieldsAt.filter {m : mem} {fs : List (Nat × memory_chunk × val)} (h : BFieldsAt m fs)
    (p : Nat × memory_chunk × val → Bool) : BFieldsAt m (fs.filter p) :=
  fun x hx => h x ((List.mem_filter.1 hx).1)

/-- A field inside `nv_bcsg_arg`, aligned for its chunk, is writable. -/
theorem BcPerm.access {m : mem} (h : BcPerm m) {o : Nat} {c : memory_chunk}
    (hhi : o + size_chunk_nat c ≤ 88) (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) :
    Mem.valid_access m c NB (zOfInt o) .Writable := by
  refine ⟨fun z hz => h z ⟨?_, ?_⟩, ?_⟩
  · have := hz.1
    show intOfZ _ ≤ intOfZ _
    change intOfZ _ ≤ intOfZ _ at this
    simp only [intOfZ_zOfInt] at this ⊢; omega
  · have := hz.2
    show intOfZ _ < intOfZ _
    change intOfZ _ < intOfZ _ at this
    simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq] at this ⊢
    omega
  · obtain ⟨k, hk⟩ := hal
    exact ⟨zOfInt k, by
      apply intOfZ_injective
      simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul]
      rw [hk, Int.mul_comm]⟩

theorem BcPerm.store {m m' : mem} {c : memory_chunk} {o : Z} {v : val} (h : BcPerm m)
    (hst : Mem.store c m NB o v = some m') : BcPerm m' :=
  fun z hz => Mem.perm_store_1 _ _ _ _ _ _ hst _ _ _ _ (h z hz)

theorem BcPerm.unch {m m' : mem} {S : block → Prop} (h : BcPerm m) (hu : Unch m m' S)
    (hn : ¬ S NB) : BcPerm m' :=
  fun o ho => (Alloc.Keep.unch hu hn).perm o _ (h o ho)

theorem BcPerm.valid {m : mem} (h : BcPerm m) : Mem.valid_block m NB :=
  Mem.perm_valid_block _ _ _ _ _ (h (zOfInt 0) ⟨by change intOfZ _ ≤ intOfZ _; simp only [intOfZ_zOfInt]; omega,
    by change intOfZ _ < intOfZ _; simp only [intOfZ_zOfInt]; omega⟩)

theorem E0Int.unch {m m' : mem} {S : block → Prop} (h : E0Int m) (hu : Unch m m' S)
    (hn : ¬ S Refine.Block.nvSgE0) : E0Int m' :=
  let ⟨x, hx⟩ := h; ⟨x, hx.unch hu hn⟩

theorem E0Int.valid {m : mem} (h : E0Int m) : Mem.valid_block m Refine.Block.nvSgE0 :=
  let ⟨_, hx⟩ := h; Alloc.valid_of_access (hx.writable 0 (by decide))

/-- `nv_bcsg_arg.f = rhs;` for a field at offset `o` with chunk `c`, storing `rhs`'s value cast
to the field's type. -/
theorem wp_setFieldB {f : function} {Q : Post} {le : temp_env} {m : mem} {fld : ident}
    {ty : Cfrontend.Ctypes.type} {rhs : expr} {o : Nat} {c : memory_chunk} {v v' : val}
    (hl : BFieldOfs fld o) (ho : o < 2 ^ 63)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v')
    (hacc : Mem.valid_access m c NB (zOfInt o) .Writable)
    (hQ : ∀ m', Mem.store c m NB (zOfInt o) v' = some m' → Q.normal E0 empty_env le m') :
    Wp xi sge f
      (sk (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_bcsg_arg» bcsgTy) fld ty) rhs))
      Q empty_env le m := by
  obtain ⟨m', hst⟩ := Mem.valid_access_store m c NB _ v' hacc
  wp_step; wp_step
  apply wp_assign_eval
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalLvalue, eval_bcsgArg]
  have e1 : typeof (expr.Efield (.Evar sparse.id.«nausparse:nv_bcsg_arg» bcsgTy) fld ty) = ty := rfl
  simp only [show typeof (.Evar sparse.id.«nausparse:nv_bcsg_arg» bcsgTy) = bcsgTy from rfl,
    show Exec.lvalOfField sge bcsgTy fld (.Vptr NB Ptrofs.zero) = _ from hl, hv]
  rw [e1, hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, hu, hst]
  exact hQ m' hst

/-- A store into `nv_bcsg_arg`, then `rest`, accumulating `BFieldsAt`. -/
theorem wp_setFieldBAcc {f : function} {Q : Post} {le : temp_env} {m₀ m : mem} {rest : statement}
    {fs : List (Nat × memory_chunk × val)} {fld : ident} {ty : Cfrontend.Ctypes.type} {rhs : expr}
    {o : Nat} {c : memory_chunk} {v v' : val}
    (hf : BFieldsAt m fs) (hc : BcPerm m) (hu : Unch m₀ m (· = NB)) (hk : Alloc.KeepA m₀ m)
    (hvd : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m z)
    (hl : BFieldOfs fld o)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v')
    (hlr : Val.load_result c v' = v')
    (hhi : o + size_chunk_nat c ≤ 88)
    (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) (hd : fs.all (SgApart o c) = true)
    (hQ : ∀ m', BFieldsAt m' ((o, c, v') :: fs) → BcPerm m' → Unch m₀ m' (· = NB) →
      Alloc.KeepA m₀ m' → (∀ z, Mem.valid_block m₀ z → Mem.valid_block m' z) →
      Wp xi sge f rest Q empty_env le m') :
    Wp xi sge f
      (.Ssequence (sk (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_bcsg_arg» bcsgTy) fld ty) rhs)) rest)
      Q empty_env le m := by
  wp_step
  refine wp_setFieldB hl (by omega) hmode hv hcast (hc.access hhi hal) ?_
  intro m' hst
  simp only [seqPost, Post.after, E0_append]
  exact hQ m' (hf.store hst hlr hd) (hc.store hst) (hu.trans (Unch.store hst rfl))
    (hk.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)))
    (fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ (hvd z h))

/-- `nv_bcsg_arg.f` for a field at offset `o` with chunk `c`. -/
theorem eval_bf {le : temp_env} {m : mem} {fld : ident} {ty : Cfrontend.Ctypes.type} {o : Nat}
    {c : memory_chunk} {v : val}
    (hl : BFieldOfs fld o) (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Mem.load c m NB (zOfInt o) = some v) :
    Exec.evalExpr sge empty_env le m (.Efield (.Evar sparse.id.«nausparse:nv_bcsg_arg» bcsgTy) fld ty) =
      some v := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalExpr, eval_bcsgArg]
  simp only [show typeof (.Evar sparse.id.«nausparse:nv_bcsg_arg» bcsgTy) = bcsgTy from rfl,
    show Exec.lvalOfField sge bcsgTy fld (.Vptr NB Ptrofs.zero) = _ from hl, Exec.derefLoc,
    hmode, Mem.loadv, hu, hv]

end NautyVerified.Proofs.Sparse.Bestcell
