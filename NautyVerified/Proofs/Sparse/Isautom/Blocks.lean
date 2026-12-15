import NautyVerified.Proofs.Sparse.Bestcell.Args

/-!
# `nv_iasg_arg`, the struct `isautom_sg` passes to `isautom_sg_core`

The blocks of the struct `nv_iasg_arg` and of `isautom_sg_core` (`find_*`, `funct_iasgCore`,
checked by the kernel), and the struct's fields
`struct nv_iasg { size_t *v; int *d,*e,*p; short *mark; size_t marksz; int digraph,n; int val;
size_t elen; }` at offsets 0, 8, 16, 24, 32, 40, 48, 52, 56, 64 (`field_*`). `IaPerm m`: its 72
bytes are writable. `IFieldsAt m fs`: each `(o, chunk, v)` of `fs` loads from the struct at
offset `o`. `wp_setFieldIAcc`: a store `nv_iasg_arg.f = rhs;` adds to it.
-/

namespace NautyVerified.Proofs.Sparse.Isautom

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

namespace Block
/-- `nv_iasg_arg`, the argument struct of `isautom_sg_core`. -/
def nvIasgArg : Common.Values.block := PArith.BinPos.Pos.of_nat 53
/-- `isautom_sg_core`. -/
def iasgCore : Common.Values.block := PArith.BinPos.Pos.of_nat 30
end Block

kernel_rfl find_nvIasgArg :
  Genv.find_symbol sge.genv_genv sparse.id.«nausparse:nv_iasg_arg» = some Block.nvIasgArg
kernel_rfl find_iasgCore :
  Genv.find_symbol sge.genv_genv sparse.id.isautom_sg_core = some Block.iasgCore
kernel_rfl funct_iasgCore : Genv.find_funct_ptr sge.genv_genv Block.iasgCore =
  some (.Internal sparse.fn.isautom_sg_core)

local notation "NI" => Block.nvIasgArg

/-- The type of `nv_iasg_arg`. -/
abbrev iasgTy : Cfrontend.Ctypes.type := .Tstruct sparse.id.«nv_iasg» Cfrontend.Ctypes.noattr

/-- `nv_iasg_arg`'s 72 bytes are writable. -/
def IaPerm (m : mem) : Prop :=
  Mem.range_perm m NI (zOfInt 0) (zOfInt 72) .Cur .Writable

/-- The field `f` of `nv_iasg_arg` at offset `o`. -/
def IFieldOfs (fld : ident) (o : Nat) : Prop :=
  Exec.lvalOfField sge iasgTy fld (.Vptr NI Ptrofs.zero) = some (NI, Ptrofs.repr (zOfInt o), .Full)

set_option maxRecDepth 100000 in
kernel_rfl field_v_eq : Exec.lvalOfField sge iasgTy sparse.id.v (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 0), .Full)
theorem field_v : IFieldOfs sparse.id.v 0 := field_v_eq

set_option maxRecDepth 100000 in
kernel_rfl field_d_eq : Exec.lvalOfField sge iasgTy sparse.id.d (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 8), .Full)
theorem field_d : IFieldOfs sparse.id.d 8 := field_d_eq

set_option maxRecDepth 100000 in
kernel_rfl field_e_eq : Exec.lvalOfField sge iasgTy sparse.id.e (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 16), .Full)
theorem field_e : IFieldOfs sparse.id.e 16 := field_e_eq

set_option maxRecDepth 100000 in
kernel_rfl field_p_eq : Exec.lvalOfField sge iasgTy sparse.id.p (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 24), .Full)
theorem field_p : IFieldOfs sparse.id.p 24 := field_p_eq

set_option maxRecDepth 100000 in
kernel_rfl field_mark_eq : Exec.lvalOfField sge iasgTy sparse.id.mark (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 32), .Full)
theorem field_mark : IFieldOfs sparse.id.mark 32 := field_mark_eq

set_option maxRecDepth 100000 in
kernel_rfl field_marksz_eq : Exec.lvalOfField sge iasgTy sparse.id.marksz (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 40), .Full)
theorem field_marksz : IFieldOfs sparse.id.marksz 40 := field_marksz_eq

set_option maxRecDepth 100000 in
kernel_rfl field_digraph_eq : Exec.lvalOfField sge iasgTy sparse.id.digraph (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 48), .Full)
theorem field_digraph : IFieldOfs sparse.id.digraph 48 := field_digraph_eq

set_option maxRecDepth 100000 in
kernel_rfl field_n_eq : Exec.lvalOfField sge iasgTy sparse.id.n (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 52), .Full)
theorem field_n : IFieldOfs sparse.id.n 52 := field_n_eq

set_option maxRecDepth 100000 in
kernel_rfl field_val_eq : Exec.lvalOfField sge iasgTy sparse.id.«val» (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 56), .Full)
theorem field_val : IFieldOfs sparse.id.«val» 56 := field_val_eq

set_option maxRecDepth 100000 in
kernel_rfl field_elen_eq : Exec.lvalOfField sge iasgTy sparse.id.elen (.Vptr NI Ptrofs.zero) =
  some (NI, Ptrofs.repr (zOfInt 64), .Full)
theorem field_elen : IFieldOfs sparse.id.elen 64 := field_elen_eq

theorem eval_iasgArg {le : temp_env} {m : mem} :
    Exec.evalExpr sge empty_env le m (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) =
      some (.Vptr NI Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, show PTree.get sparse.id.«nausparse:nv_iasg_arg»
    (empty_env : env) = none from rfl, find_nvIasgArg, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode]

theorem lval_iasgArg {le : temp_env} {m : mem} :
    Exec.evalLvalue sge empty_env le m (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) =
      some (NI, Ptrofs.zero, .Full) := by
  simp only [Exec.evalLvalue, Exec.lvalOfVar, show PTree.get sparse.id.«nausparse:nv_iasg_arg»
    (empty_env : env) = none from rfl, find_nvIasgArg]

/-- Each `(o, chunk, v)` of `fs` loads from `nv_iasg_arg` at offset `o`. -/
def IFieldsAt (m : mem) (fs : List (Nat × memory_chunk × val)) : Prop :=
  ∀ x ∈ fs, Mem.load x.2.1 m NI (zOfInt x.1) = some x.2.2

theorem IFieldsAt.store {m m' : mem} {fs : List (Nat × memory_chunk × val)} {o : Nat}
    {c : memory_chunk} {v : val} (h : IFieldsAt m fs) (hst : Mem.store c m NI (zOfInt o) v = some m')
    (hlr : Val.load_result c v = v) (hd : fs.all (SgApart o c) = true) :
    IFieldsAt m' ((o, c, v) :: fs) := by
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

/-- A field inside `nv_iasg_arg`, aligned for its chunk, is writable. -/
theorem IaPerm.access {m : mem} (h : IaPerm m) {o : Nat} {c : memory_chunk}
    (hhi : o + size_chunk_nat c ≤ 72) (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) :
    Mem.valid_access m c NI (zOfInt o) .Writable := by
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

theorem IaPerm.store {m m' : mem} {c : memory_chunk} {b : block} {o : Z} {v : val} (h : IaPerm m)
    (hst : Mem.store c m b o v = some m') : IaPerm m' :=
  fun z hz => Mem.perm_store_1 _ _ _ _ _ _ hst _ _ _ _ (h z hz)

theorem IaPerm.unch {m m' : mem} {S : block → Prop} (h : IaPerm m) (hu : Unch m m' S)
    (hn : ¬ S NI) : IaPerm m' :=
  fun o ho => (Alloc.Keep.unch hu hn).perm o _ (h o ho)

theorem IaPerm.valid {m : mem} (h : IaPerm m) : Mem.valid_block m NI :=
  Mem.perm_valid_block _ _ _ _ _ (h (zOfInt 0) ⟨by change intOfZ _ ≤ intOfZ _; simp only [intOfZ_zOfInt]; omega,
    by change intOfZ _ < intOfZ _; simp only [intOfZ_zOfInt]; omega⟩)

/-- `nv_iasg_arg.f = rhs;` for a field at offset `o` with chunk `c`. -/
theorem wp_setFieldI {f : function} {Q : Post} {le : temp_env} {m : mem} {fld : ident}
    {ty : Cfrontend.Ctypes.type} {rhs : expr} {o : Nat} {c : memory_chunk} {v v' : val}
    (hl : IFieldOfs fld o) (ho : o < 2 ^ 63)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v')
    (hacc : Mem.valid_access m c NI (zOfInt o) .Writable)
    (hQ : ∀ m', Mem.store c m NI (zOfInt o) v' = some m' → Q.normal E0 empty_env le m') :
    Wp xi sge f
      (sk (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) fld ty) rhs))
      Q empty_env le m := by
  obtain ⟨m', hst⟩ := Mem.valid_access_store m c NI _ v' hacc
  wp_step; wp_step
  apply wp_assign_eval
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalLvalue, eval_iasgArg]
  have e1 : typeof (expr.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) fld ty) = ty := rfl
  simp only [show typeof (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) = iasgTy from rfl,
    show Exec.lvalOfField sge iasgTy fld (.Vptr NI Ptrofs.zero) = _ from hl, hv]
  rw [e1, hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, hu, hst]
  exact hQ m' hst

/-- A store into `nv_iasg_arg`, then `rest`, accumulating `IFieldsAt`. -/
theorem wp_setFieldIAcc {f : function} {Q : Post} {le : temp_env} {m₀ m : mem} {rest : statement}
    {fs : List (Nat × memory_chunk × val)} {fld : ident} {ty : Cfrontend.Ctypes.type} {rhs : expr}
    {o : Nat} {c : memory_chunk} {v v' : val}
    (hf : IFieldsAt m fs) (hc : IaPerm m) (hu : Unch m₀ m (· = NI)) (hk : Alloc.KeepA m₀ m)
    (hvd : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m z)
    (hl : IFieldOfs fld o)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v')
    (hlr : Val.load_result c v' = v')
    (hhi : o + size_chunk_nat c ≤ 72)
    (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) (hd : fs.all (SgApart o c) = true)
    (hQ : ∀ m', IFieldsAt m' ((o, c, v') :: fs) → IaPerm m' → Unch m₀ m' (· = NI) →
      Alloc.KeepA m₀ m' → (∀ z, Mem.valid_block m₀ z → Mem.valid_block m' z) →
      Wp xi sge f rest Q empty_env le m') :
    Wp xi sge f
      (.Ssequence (sk (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) fld ty) rhs)) rest)
      Q empty_env le m := by
  wp_step
  refine wp_setFieldI hl (by omega) hmode hv hcast (hc.access hhi hal) ?_
  intro m' hst
  simp only [seqPost, Post.after, E0_append]
  exact hQ m' (hf.store hst hlr hd) (hc.store hst) (hu.trans (Unch.store hst rfl))
    (hk.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)))
    (fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ (hvd z h))

/-- `nv_iasg_arg.f` for a field at offset `o` with chunk `c`. -/
theorem eval_if {le : temp_env} {m : mem} {fld : ident} {ty : Cfrontend.Ctypes.type} {o : Nat}
    {c : memory_chunk} {v : val}
    (hl : IFieldOfs fld o) (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Mem.load c m NI (zOfInt o) = some v) :
    Exec.evalExpr sge empty_env le m (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) fld ty) =
      some v := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalExpr, eval_iasgArg]
  simp only [show typeof (.Evar sparse.id.«nausparse:nv_iasg_arg» iasgTy) = iasgTy from rfl,
    show Exec.lvalOfField sge iasgTy fld (.Vptr NI Ptrofs.zero) = _ from hl, Exec.derefLoc,
    hmode, Mem.loadv, hu, hv]

end NautyVerified.Proofs.Sparse.Isautom
