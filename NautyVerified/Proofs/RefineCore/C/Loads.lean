import NautyVerified.Proofs.RefineCore.C.Args
import NautyVerified.Proofs.RefineCore.C.Spec

/-!
# `refine_core`'s field loads

`coreLoads`: the nine loads `g = r->g; … ; n = r->n;` (not `workset`, `bucket`, `workperm`,
which the body takes from the globals) from the struct at `(bR, 0)` that `FieldsR` describes.
`wp_coreLoads` leaves the temporaries `coreLoaded L n le`.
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

kernel_rfl fieldR_g : ∀ b o, Exec.lvalOfField ge refTy dense.id.«g» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), .Full)
kernel_rfl fieldR_lab : ∀ b o, Exec.lvalOfField ge refTy dense.id.«lab» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 8)), .Full)
kernel_rfl fieldR_ptn : ∀ b o, Exec.lvalOfField ge refTy dense.id.«ptn» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 16)), .Full)
kernel_rfl fieldR_numcells : ∀ b o, Exec.lvalOfField ge refTy dense.id.«numcells» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 24)), .Full)
kernel_rfl fieldR_count : ∀ b o, Exec.lvalOfField ge refTy dense.id.«count» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 32)), .Full)
kernel_rfl fieldR_active : ∀ b o, Exec.lvalOfField ge refTy dense.id.«active» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 40)), .Full)
kernel_rfl fieldR_level : ∀ b o, Exec.lvalOfField ge refTy dense.id.«level» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72)), .Full)
kernel_rfl fieldR_m : ∀ b o, Exec.lvalOfField ge refTy dense.id.«m» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 76)), .Full)
kernel_rfl fieldR_n : ∀ b o, Exec.lvalOfField ge refTy dense.id.«n» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 80)), .Full)
kernel_rfl fieldR_save : ∀ b o, Exec.lvalOfField ge refTy dense.id.«save» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)), .Full)

theorem unsigned_zero' : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := by decide

/-- `r->f`, for `r` holding `(bR, 0)`. -/
theorem eval_rFld {le : temp_env} {m : mem} {fld : ident} {t : Cfrontend.Ctypes.type} {bR : block}
    {k : Nat} {c : memory_chunk} {v : val}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR Ptrofs.zero))
    (hl : Exec.lvalOfField ge refTy fld (.Vptr bR Ptrofs.zero) =
      some (bR, Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat k)), .Full))
    (hk : k < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m bR (zOfInt k) = some v) :
    Exec.evalExpr ge empty_env le m (rFld fld t) = some v := by
  have hu := unsigned_addK (o := Ptrofs.zero) (k := k) (by rw [unsigned_zero']; omega)
  rw [unsigned_zero', Int.zero_add] at hu
  simp only [rFld, rDeref, Exec.evalExpr, hr, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode refTy = .By_copy from rfl, typeof, hl, Exec.derefLoc,
    hmode, Mem.loadv, hu, hv]

theorem wp_loadR {f : function} {Q : Post} {le : temp_env} {m : mem} {x fld : ident}
    {t : Cfrontend.Ctypes.type} {bR : block} {k : Nat} {c : memory_chunk} {v : val} {rest : statement}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR Ptrofs.zero))
    (hl : Exec.lvalOfField ge refTy fld (.Vptr bR Ptrofs.zero) =
      some (bR, Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat k)), .Full))
    (hk : k < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m bR (zOfInt k) = some v)
    (hQ : Wp xi ge f rest Q empty_env (PTree.set x v le) m) :
    Wp xi ge f (.Ssequence (sk (.Sset x (rFld fld t))) rest) Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_rFld hr hl hk hmode hv]
  simp only [seqPost, Post.after, E0_append]
  exact hQ

/-- The temporaries after `coreLoads`, from `le`. -/
def coreLoaded {n : Nat} (L : Loc) (le : temp_env) : temp_env :=
  PTree.set dense.id.«n» (.Vint (ir n))
  (PTree.set dense.id.«m» (.Vint (ir L.M))
  (PTree.set dense.id.«level» (.Vint (ir L.level))
  (PTree.set dense.id.«active» (.Vptr L.ba L.aofs)
  (PTree.set dense.id.«count» (.Vptr L.bc L.cofs)
  (PTree.set dense.id.«numcells» (.Vptr L.bn L.nofs)
  (PTree.set dense.id.«ptn» (.Vptr L.bp L.pofs)
  (PTree.set dense.id.«lab» (.Vptr L.bl L.lofs)
  (PTree.set dense.id.«g» (.Vptr L.bg L.gofs) le))))))))

/-- `coreLoads`: the nine field loads. -/
theorem wp_coreLoads {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {n : Nat} {L : Loc} {bR : block}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR Ptrofs.zero)) (hF : FieldsR m bR L n)
    (hQ : Wp xi ge f rest Q empty_env (coreLoaded (n := n) L le) m) :
    Wp xi ge f (coreLoads rest) Q empty_env le m := by
  obtain ⟨h0, h8, h16, h24, h32, h40, -, -, -, h72, h76, h80⟩ := hF
  have g : ∀ x v (le' : temp_env), x ≠ dense.id.«r» →
      PTree.get dense.id.«r» le' = some (.Vptr bR Ptrofs.zero) →
      PTree.get dense.id.«r» (PTree.set x v le') = some (.Vptr bR Ptrofs.zero) :=
    fun x v le' hx h => by rw [temps_gso _ _ (Ne.symm hx)]; exact h
  refine wp_loadR hr (fieldR_g _ _) (by decide) rfl h0 ?_
  have r1 := g dense.id.«g» (.Vptr L.bg L.gofs) _ (by decide) hr
  refine wp_loadR r1 (fieldR_lab _ _) (by decide) rfl h8 ?_
  have r2 := g dense.id.«lab» (.Vptr L.bl L.lofs) _ (by decide) r1
  refine wp_loadR r2 (fieldR_ptn _ _) (by decide) rfl h16 ?_
  have r3 := g dense.id.«ptn» (.Vptr L.bp L.pofs) _ (by decide) r2
  refine wp_loadR r3 (fieldR_numcells _ _) (by decide) rfl h24 ?_
  have r4 := g dense.id.«numcells» (.Vptr L.bn L.nofs) _ (by decide) r3
  refine wp_loadR r4 (fieldR_count _ _) (by decide) rfl h32 ?_
  have r5 := g dense.id.«count» (.Vptr L.bc L.cofs) _ (by decide) r4
  refine wp_loadR r5 (fieldR_active _ _) (by decide) rfl h40 ?_
  have r6 := g dense.id.«active» (.Vptr L.ba L.aofs) _ (by decide) r5
  refine wp_loadR r6 (fieldR_level _ _) (by decide) rfl h72 ?_
  have r7 := g dense.id.«level» (.Vint (ir L.level)) _ (by decide) r6
  refine wp_loadR r7 (fieldR_m _ _) (by decide) rfl h76 ?_
  have r8 := g dense.id.«m» (.Vint (ir L.M)) _ (by decide) r7
  refine wp_loadR r8 (fieldR_n _ _) (by decide) rfl h80 ?_
  exact hQ

end NautyVerified.Proofs.Refine
