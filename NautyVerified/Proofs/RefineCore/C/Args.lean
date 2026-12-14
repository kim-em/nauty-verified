import NautyVerified.Proofs.Refine.TrivFoot
import NautyVerified.Proofs.Refine.CellsCall
import NautyVerified.Proofs.RefineCore.C.Loop

/-!
# `refine_core`'s stores into `r->triv` and `r->cells`

`r` points at the `struct nv_ref` at `(bR, o)`; its members `triv` and `cells` are at offsets
328 and 216 (`fieldR_triv`, `fieldR_cells`), so `r->triv` and `r->cells` evaluate to
`(bR, o + 328)` and `(bR, o + 216)` (`eval_trivArgC`, `eval_cellsArgC`).
`wp_setFieldAccAt` is `wp_setFieldAcc` for a struct at any `(b, o)`, with `FieldsAtB` and
`StructOk` in place of `FieldsAt` and `CellsOk`; `wp_trivArgsC` is `wp_trivArgs` into
`r->triv`, on `TmpC` and the global `bucket`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty
open NautyVerified.Proofs.Set (sk)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

kernel_rfl fieldR_triv : ∀ b o, Exec.lvalOfField ge refTy dense.id.«triv» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 328)), .Full)
kernel_rfl fieldR_cells : ∀ b o, Exec.lvalOfField ge refTy dense.id.«cells» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 216)), .Full)

/-- `r->triv`, for `r` holding `(bR, o)`. -/
theorem eval_trivArgC {le : temp_env} {m : mem} {bR : block} {o : ptrofs}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR o)) :
    Exec.evalExpr ge empty_env le m trivArgC =
      some (.Vptr bR (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 328)))) := by
  simp only [trivArgC, rDeref, Exec.evalExpr, hr, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode refTy = .By_copy from rfl, typeof, fieldR_triv,
    Exec.derefLoc, show Cfrontend.Ctypes.access_mode trivTy = .By_copy from rfl]

/-- `r->cells`, for `r` holding `(bR, o)`. -/
theorem eval_cellsArgC {le : temp_env} {m : mem} {bR : block} {o : ptrofs}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR o)) :
    Exec.evalExpr ge empty_env le m cellsArgC =
      some (.Vptr bR (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 216)))) := by
  simp only [cellsArgC, rDeref, Exec.evalExpr, hr, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode refTy = .By_copy from rfl, typeof, fieldR_cells,
    Exec.derefLoc, show Cfrontend.Ctypes.access_mode cellsTy = .By_copy from rfl]

theorem unsigned_nonneg (o : ptrofs) : 0 ≤ intOfZ (Ptrofs.unsigned o) := by
  rw [intOfZ_Ptrofs_unsigned]; omega

/-- A store into a field at offset `k` of the struct at `(b, o)` that `A` evaluates to, then
`rest`, accumulating `FieldsAtB`. -/
theorem wp_setFieldAccAt {f : function} {Q : Post} {le : temp_env} {m₀ m : mem} {rest : statement}
    {b : block} {o : ptrofs} {w : Nat}
    {fs : List (Nat × memory_chunk × val)} {fld : ident} {A : expr} {sTy : Cfrontend.Ctypes.type}
    {ty : Cfrontend.Ctypes.type} {rhs : expr}
    {k : Nat} {c : memory_chunk} {v : val} (i : Nat)
    (hfit : intOfZ (Ptrofs.unsigned o) + 8 * w < 2 ^ 64)
    (hf : FieldsAtB b o m fs) (hc : StructOk b o w m) (hu : Unch m₀ m (· = b))
    (hk : Alloc.KeepA m₀ m) {ls : List Hybrid.Footprint.Loc} (hag : Hybrid.Footprint.Agrees m₀ ls m)
    (hl8 : (⟨b, o, 8 * w, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (hl : Exec.lvalOfField ge sTy fld (.Vptr b o) =
      some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat k)), .Full))
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr ge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v)
    (hlr : Val.load_result c v = v)
    (hi : i < w) (hlo : 8 * i ≤ k) (hhi : k + size_chunk_nat c ≤ 8 * i + 8)
    (hal : (intOfZ (align_chunk c)) ∣ (k : Int)) (hd : fs.all (FieldApart k c) = true)
    (hQ : ∀ m', FieldsAtB b o m' ((k, c, v) :: fs) → StructOk b o w m' → Unch m₀ m' (· = b) →
      Alloc.KeepA m₀ m' → Hybrid.Footprint.Agrees m₀ ls m' → Wp xi ge f rest Q empty_env le m')
    (hA : ∀ m, Exec.evalExpr ge empty_env le m A = some (.Vptr b o))
    (htA : typeof A = sTy := by rfl) :
    Wp xi ge f (.Ssequence (sk (.Sassign (.Efield A fld ty) rhs)) rest) Q empty_env le m := by
  have hacc := hc.access hi hlo hhi hal
  obtain ⟨m', hst⟩ := Mem.valid_access_store m c b _ v hacc
  have hko : intOfZ (Ptrofs.unsigned o) + k < 2 ^ 64 := by
    have : size_chunk_nat c ≥ 0 := Nat.zero_le _
    omega
  wp_step; wp_step; wp_step
  apply wp_assign_eval
  rw [Exec.evalLvalue, hA m]
  have e1 : typeof (expr.Efield A fld ty) = ty := rfl
  simp only [htA, hl, hv]
  rw [e1, hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, unsigned_addK hko, hst]
  simp only [seqPost, Post.after, E0_append]
  exact hQ m' (hf.store hst hlr hd) (hc.store hst) (hu.trans (Unch.store hst rfl))
    (hk.trans (Alloc.KeepA.store hst (by
      rw [intOfZ_zOfInt]; have := unsigned_nonneg o; omega)))
    (hag.store hst fun z h1 h2 => ⟨_, hl8, rfl, rfl,
      by simp only [intOfZ_zOfInt] at h1 h2; dsimp only; omega,
      by simp only [intOfZ_zOfInt] at h1 h2; dsimp only; push_cast; omega⟩)

/-- `ofs + 328`, where `r->triv` is. -/
abbrev oT (o : ptrofs) : ptrofs := Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 328))

/-- `ofs + 216`, where `r->cells` is. -/
abbrev oC (o : ptrofs) : ptrofs := Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 216))

/-- The thirteen stores of `refine_trivial`'s arguments into `r->triv`. -/
theorem wp_trivArgsC {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {n : Nat} {L : Loc} {st : RefineSt n} {split1 : Nat} {bR : block} {o : ptrofs}
    (ht : TmpC le L st) (hr : PTree.get dense.id.«r» le = some (.Vptr bR o))
    (hfit : intOfZ (Ptrofs.unsigned (oT o)) + 88 < 2 ^ 64)
    (hs1 : PTree.get dense.id.split1 le = some (.Vint (ir split1)))
    (hpB : ∀ m', Unch m m' (· = bR) →
      Mem.load .Mint64 m' Block.naugraphBucket (zOfInt 0) = some (.Vptr L.bB Ptrofs.zero))
    (hc : StructOk bR (oT o) 11 m)
    (hQ : ∀ m', FieldsAtB bR (oT o) m' (trivFields L st split1) → StructOk bR (oT o) 11 m' →
      Unch m m' (· = bR) → Alloc.KeepA m m' →
      Hybrid.Footprint.Agrees m [⟨bR, oT o, 88, true, false⟩] m' → Wp xi ge f rest Q empty_env le m') :
    Wp xi ge f (trivArgsC rest) Q empty_env le m := by
  have hm0 : Unch m m (· = bR) := Unch.refl _ _
  have hk0 : Alloc.KeepA m m := Alloc.KeepA.refl _
  have hf0 : FieldsAtB bR (oT o) m [] := fun _ h => absurd h (List.not_mem_nil)
  have hg0 : Hybrid.Footprint.Agrees m [⟨bR, oT o, 8 * 11, true, false⟩] m := Hybrid.Footprint.Agrees.refl _ _
  have hl8 : (⟨bR, oT o, 8 * 11, true, false⟩ : Hybrid.Footprint.Loc) ∈ [⟨bR, oT o, 8 * 11, true, false⟩] :=
    List.mem_singleton_self _
  have hA : ∀ m, Exec.evalExpr ge empty_env le m trivArgC = some (.Vptr bR (oT o)) :=
    fun _ => eval_trivArgC hr
  have hfit' : intOfZ (Ptrofs.unsigned (oT o)) + 8 * 11 < 2 ^ 64 := by omega
  refine wp_setFieldAccAt 0 hfit' hf0 hc hm0 hk0 hg0 hl8 (fieldT_gAt _ _) rfl (by simp only [Exec.evalExpr]; exact ht.g) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m1 hf1 hc1 hu1 hk1 hg1
  refine wp_setFieldAccAt 1 hfit' hf1 hc1 hu1 hk1 hg1 hl8 (fieldT_labAt _ _) rfl (by simp only [Exec.evalExpr, pi]; exact ht.lab) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m2 hf2 hc2 hu2 hk2 hg2
  refine wp_setFieldAccAt 2 hfit' hf2 hc2 hu2 hk2 hg2 hl8 (fieldT_ptnAt _ _) rfl (by simp only [Exec.evalExpr, pi]; exact ht.ptn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m3 hf3 hc3 hu3 hk3 hg3
  refine wp_setFieldAccAt 3 hfit' hf3 hc3 hu3 hk3 hg3 hl8 (fieldT_numcellsAt _ _) rfl (by simp only [Exec.evalExpr, pi]; exact ht.numcells) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m4 hf4 hc4 hu4 hk4 hg4
  refine wp_setFieldAccAt 4 hfit' hf4 hc4 hu4 hk4 hg4 hl8 (fieldT_countAt _ _) rfl (by simp only [Exec.evalExpr, pi]; exact ht.count) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m5 hf5 hc5 hu5 hk5 hg5
  refine wp_setFieldAccAt 5 hfit' hf5 hc5 hu5 hk5 hg5 hl8 (fieldT_activeAt _ _) rfl (by simp only [Exec.evalExpr, Set.pv]; exact ht.active) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m6 hf6 hc6 hu6 hk6 hg6
  refine wp_setFieldAccAt 6 hfit' hf6 hc6 hu6 hk6 hg6 hl8 (fieldT_bucketAt _ _) rfl (evalGi find_naugraphBucket (hpB m6 hu6)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m7 hf7 hc7 hu7 hk7 hg7
  refine wp_setFieldAccAt 7 hfit' hf7 hc7 hu7 hk7 hg7 hl8 (fieldT_levelAt _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.level) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m8 hf8 hc8 hu8 hk8 hg8
  refine wp_setFieldAccAt 7 hfit' hf8 hc8 hu8 hk8 hg8 hl8 (fieldT_mAt _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.m) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m9 hf9 hc9 hu9 hk9 hg9
  refine wp_setFieldAccAt 8 hfit' hf9 hc9 hu9 hk9 hg9 hl8 (fieldT_nAt _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.n) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m10 hf10 hc10 hu10 hk10 hg10
  refine wp_setFieldAccAt 8 hfit' hf10 hc10 hu10 hk10 hg10 hl8 (fieldT_split1At _ _) rfl (by simp only [Exec.evalExpr, tv]; exact hs1) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m11 hf11 hc11 hu11 hk11 hg11
  refine wp_setFieldAccAt 9 hfit' hf11 hc11 hu11 hk11 hg11 hl8 (fieldT_hintAt _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.hint) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m12 hf12 hc12 hu12 hk12 hg12
  refine wp_setFieldAccAt 10 hfit' hf12 hc12 hu12 hk12 hg12 hl8 (fieldT_longcodeAt _ _) rfl (by simp only [Exec.evalExpr]; exact ht.longcode) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m13 hf13 hc13 hu13 hk13 hg13
  exact hQ m13 hf13 hc13 hu13 hk13 hg13

end NautyVerified.Proofs.Refine
