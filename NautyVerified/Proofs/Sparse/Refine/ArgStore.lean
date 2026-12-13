import NautyVerified.Proofs.Sparse.Refine.Wide
import NautyVerified.Proofs.Alloc.KeepV

/-!
# `refine_sg`'s stores into `nv_sg_arg`

`wp_setFieldS`: `nv_sg_arg.f = e;` stores `e`'s value at `f`'s offset in the
struct's block `Block.nvSgArg`, which `SgArgOk` makes writable.
`SgFieldsAt m fs`: each `(o, chunk, v)` of `fs` loads from the struct at offset
`o`; `wp_setFieldSAcc` adds a store to it, changing only the struct's block.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The type of `nv_sg_arg`. -/
abbrev sgArgTy : Cfrontend.Ctypes.type := .Tstruct id.«nv_sg» Cfrontend.Ctypes.noattr

local notation "N" => Block.nvSgArg

/-- The field `f` of `nv_sg_arg` at offset `o`. -/
def FieldOfs (fld : ident) (o : Nat) : Prop :=
  Exec.lvalOfField sge sgArgTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full)

set_option maxRecDepth 100000 in
kernel_rfl field_init : Exec.lvalOfField sge sgArgTy id.«init» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 144), .Full)

theorem eval_sgArg {le : temp_env} {m : mem} :
    Exec.evalExpr sge empty_env le m (.Evar id.«nausparse:nv_sg_arg» sgArgTy) =
      some (.Vptr N Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, show PTree.get id.«nausparse:nv_sg_arg»
    (empty_env : env) = none from rfl, find_nvSgArg, Exec.derefLoc, Cfrontend.Ctypes.access_mode]

/-- Each `(o, chunk, v)` of `fs` loads from `nv_sg_arg` at offset `o`. -/
def SgFieldsAt (m : mem) (fs : List (Nat × memory_chunk × val)) : Prop :=
  ∀ x ∈ fs, Mem.load x.2.1 m N (zOfInt x.1) = some x.2.2

/-- Two fields share no byte. -/
def SgApart (o : Nat) (c : memory_chunk) (x : Nat × memory_chunk × val) : Bool :=
  x.1 + size_chunk_nat x.2.1 ≤ o || o + size_chunk_nat c ≤ x.1

theorem size_chunk_eq (k : memory_chunk) : intOfZ (size_chunk k) = (size_chunk_nat k : Int) := by
  cases k <;> rfl

theorem SgFieldsAt.store {m m' : mem} {fs : List (Nat × memory_chunk × val)} {o : Nat}
    {c : memory_chunk} {v : val} (h : SgFieldsAt m fs) (hst : Mem.store c m N (zOfInt o) v = some m')
    (hlr : Val.load_result c v = v) (hd : fs.all (SgApart o c) = true) :
    SgFieldsAt m' ((o, c, v) :: fs) := by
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

/-- A field inside `nv_sg_arg`, aligned for its chunk, is writable. -/
theorem SgArgOk.access {m : mem} (h : SgArgOk m) {o : Nat} {c : memory_chunk}
    (hhi : o + size_chunk_nat c ≤ 480) (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) :
    Mem.valid_access m c N (zOfInt o) .Writable := by
  refine ⟨fun z hz => h.1 z ⟨?_, ?_⟩, ?_⟩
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

/-- A store below the tail keeps `SgArgOk`. -/
theorem SgArgOk.store {m m' : mem} {c : memory_chunk} {o : Nat} {v : val} (h : SgArgOk m)
    (hst : Mem.store c m N (zOfInt o) v = some m') (hlo : o + size_chunk_nat c ≤ 148) : SgArgOk m' :=
  ⟨fun z hz => Mem.perm_store_1 _ _ _ _ _ _ hst _ _ _ _ (h.1 z hz), fun p h1 h2 => by
    obtain ⟨x, hx⟩ := h.2 p h1 h2
    refine ⟨x, ?_⟩
    rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr ?_))]
    · exact hx
    · show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]; omega⟩

/-- `nv_sg_arg.f = rhs;` for a field at offset `o` with chunk `c`. -/
theorem wp_setFieldS {Q : Post} {le : temp_env} {m : mem} {fld : ident}
    {ty : Cfrontend.Ctypes.type} {rhs : expr} {o : Nat} {c : memory_chunk} {v : val}
    (hl : FieldOfs fld o) (ho : o < 2 ^ 63)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v)
    (hacc : Mem.valid_access m c N (zOfInt o) .Writable)
    (hQ : ∀ m', Mem.store c m N (zOfInt o) v = some m' → Q.normal E0 empty_env le m') :
    Wp xi sge sparse.fn.refine_sg
      (sk (.Sassign (.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld ty) rhs)) Q empty_env le m := by
  obtain ⟨m', hst⟩ := Mem.valid_access_store m c N _ v hacc
  wp_step; wp_step
  apply wp_assign_eval
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalLvalue, eval_sgArg]
  have e1 : typeof (expr.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld ty) = ty := rfl
  simp only [show typeof (.Evar id.«nausparse:nv_sg_arg» sgArgTy) = sgArgTy from rfl,
    show Exec.lvalOfField sge sgArgTy fld (.Vptr N Ptrofs.zero) = _ from hl, hv]
  rw [e1, hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, hu, hst]
  exact hQ m' hst

/-- A store into `nv_sg_arg`, then `rest`, accumulating `SgFieldsAt`. -/
theorem wp_setFieldSAcc {Q : Post} {le : temp_env} {m₀ m : mem} {rest : statement}
    {fs : List (Nat × memory_chunk × val)} {fld : ident} {ty : Cfrontend.Ctypes.type} {rhs : expr}
    {o : Nat} {c : memory_chunk} {v : val}
    (hf : SgFieldsAt m fs) (hc : SgArgOk m) (hu : Unch m₀ m (· = N)) (hk : Alloc.KeepA m₀ m)
    (hl : FieldOfs fld o)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v)
    (hlr : Val.load_result c v = v)
    (hhi : o + size_chunk_nat c ≤ 148)
    (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) (hd : fs.all (SgApart o c) = true)
    (hQ : ∀ m', SgFieldsAt m' ((o, c, v) :: fs) → SgArgOk m' → Unch m₀ m' (· = N) →
      Alloc.KeepA m₀ m' → Wp xi sge sparse.fn.refine_sg rest Q empty_env le m') :
    Wp xi sge sparse.fn.refine_sg
      (.Ssequence (sk (.Sassign (.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld ty) rhs)) rest)
      Q empty_env le m := by
  wp_step
  refine wp_setFieldS hl (by omega) hmode hv hcast (hc.access (by omega) hal) ?_
  intro m' hst
  simp only [seqPost, Post.after, E0_append]
  exact hQ m' (hf.store hst hlr hd) (hc.store hst hhi) (hu.trans (Unch.store hst rfl))
    (hk.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)))

/-- A change of `nv_sg_arg` alone is a `WFrame`. -/
theorem WFrame.ofSgArg {n : Nat} {L : Loc} {m m' : mem} (hok : Ok n L) (hu : Unch m m' (· = N))
    (hv : ∀ z, Mem.valid_block m z → Mem.valid_block m' z) : WFrame L m m' :=
  ⟨hu.mono fun z hz => .inl (.inr (hz ▸ by decide)),
    fun z hz => Alloc.Keep.unch hu (hok.sgw z (by
      simp only [Loc.cblocks, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [Loc.wblocks])), hv⟩

/-- A store into `nv_sg_arg` is a `WFrame`. -/
theorem WFrame.sgStore {n : Nat} {L : Loc} {m m' : mem} {c : memory_chunk} {o : Z} {v : val}
    (hok : Ok n L) (hst : Mem.store c m N o v = some m') : WFrame L m m' :=
  WFrame.ofSgArg hok (Unch.store hst rfl) fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ h

end NautyVerified.Proofs.Sparse.Refine
