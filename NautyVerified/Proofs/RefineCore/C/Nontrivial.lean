import NautyVerified.Proofs.RefineCore.C.Trivial
import NautyVerified.Proofs.RefineCore.C.Plain
import NautyVerified.Proofs.RefineCells.Hex
import NautyVerified.Proofs.RefineCells.HexList

/-!
# `refine_core`'s nontrivial pass

`nontrivialC` is `refine`'s old pass (`EMPTYSET`, the splitter's labels into `workset`, the
word window, `MASH`) with `refine_cells`'s arguments stored into `r->cells`
(`wp_cellsArgsC`) and the call `refine_cells(&r->cells)` (`wp_cellsCallC`, through
`refineCells_satisfiesAt` at `(bR, 216)`), and `hint`, `maxpos` reloaded from the struct.
`wp_cellsCallC` gives its continuation the callee's certificate and frame, for the
certificate of `refine_core`; `wp_nontrivialC` is the pass as a `NontrivialPassK`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Alloc (Keep malloced_array)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The seventeen stores of `refine_cells`'s arguments into `r->cells`. -/
theorem wp_cellsArgsC {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {n : Nat} {L : Loc} {st : RefineSt n} {lo w : Nat} {bR : block} {o : ptrofs}
    (ht : TmpC le L st) (hr : PTree.get dense.id.«r» le = some (.Vptr bR o))
    (hfit : intOfZ (Ptrofs.unsigned (oC o)) + 112 < 2 ^ 64)
    (hlo : PTree.get dense.id.wlo le = some (.Vint (ir lo)))
    (hwn : PTree.get dense.id.wn le = some (.Vint (ir w)))
    (hpS : ∀ m', Unch m m' (· = bR) →
      Mem.load .Mint64 m' Block.naugraphWorkset (zOfInt 0) = some (.Vptr L.bS Ptrofs.zero))
    (hpB : ∀ m', Unch m m' (· = bR) →
      Mem.load .Mint64 m' Block.naugraphBucket (zOfInt 0) = some (.Vptr L.bB Ptrofs.zero))
    (hpW : ∀ m', Unch m m' (· = bR) →
      Mem.load .Mint64 m' Block.naugraphWorkperm (zOfInt 0) = some (.Vptr L.bW Ptrofs.zero))
    (hc : StructOk bR (oC o) 14 m)
    (hQ : ∀ m', FieldsAtB bR (oC o) m' (cellsFields L st lo w) → StructOk bR (oC o) 14 m' →
      Unch m m' (· = bR) → Alloc.KeepA m m' →
      Hybrid.Footprint.Agrees m [⟨bR, oC o, 112, true, false⟩] m' → Wp xi ge f rest Q empty_env le m') :
    Wp xi ge f (cellsArgsC rest) Q empty_env le m := by
  have hm0 : Unch m m (· = bR) := Unch.refl _ _
  have hk0 : Alloc.KeepA m m := Alloc.KeepA.refl _
  have hf0 : FieldsAtB bR (oC o) m [] := fun _ h => absurd h (List.not_mem_nil)
  have hg0 : Hybrid.Footprint.Agrees m [⟨bR, oC o, 8 * 14, true, false⟩] m := Hybrid.Footprint.Agrees.refl _ _
  have hl8 : (⟨bR, oC o, 8 * 14, true, false⟩ : Hybrid.Footprint.Loc) ∈ [⟨bR, oC o, 8 * 14, true, false⟩] :=
    List.mem_singleton_self _
  have hA : ∀ m, Exec.evalExpr ge empty_env le m cellsArgC = some (.Vptr bR (oC o)) :=
    fun _ => eval_cellsArgC hr
  have hfit' : intOfZ (Ptrofs.unsigned (oC o)) + 8 * 14 < 2 ^ 64 := by omega
  refine wp_setFieldAccAt 0 hfit' hf0 hc hm0 hk0 hg0 hl8 (RefineCells.lf_g _ _) rfl (by simp only [Exec.evalExpr]; exact ht.g) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m1 hf1 hc1 hu1 hk1 hg1
  refine wp_setFieldAccAt 1 hfit' hf1 hc1 hu1 hk1 hg1 hl8 (RefineCells.lf_lab _ _) rfl (by simp only [Exec.evalExpr, pi]; exact ht.lab) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m2 hf2 hc2 hu2 hk2 hg2
  refine wp_setFieldAccAt 2 hfit' hf2 hc2 hu2 hk2 hg2 hl8 (RefineCells.lf_ptn _ _) rfl (by simp only [Exec.evalExpr, pi]; exact ht.ptn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m3 hf3 hc3 hu3 hk3 hg3
  refine wp_setFieldAccAt 3 hfit' hf3 hc3 hu3 hk3 hg3 hl8 (RefineCells.lf_numcells _ _) rfl (by simp only [Exec.evalExpr, pi]; exact ht.numcells) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m4 hf4 hc4 hu4 hk4 hg4
  refine wp_setFieldAccAt 4 hfit' hf4 hc4 hu4 hk4 hg4 hl8 (RefineCells.lf_count _ _) rfl (by simp only [Exec.evalExpr, pi]; exact ht.count) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m5 hf5 hc5 hu5 hk5 hg5
  refine wp_setFieldAccAt 5 hfit' hf5 hc5 hu5 hk5 hg5 hl8 (RefineCells.lf_active _ _) rfl (by simp only [Exec.evalExpr, Set.pv]; exact ht.active) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m6 hf6 hc6 hu6 hk6 hg6
  refine wp_setFieldAccAt 6 hfit' hf6 hc6 hu6 hk6 hg6 hl8 (RefineCells.lf_workset _ _) rfl (evalG find_naugraphWorkset (hpS m6 hu6)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m7 hf7 hc7 hu7 hk7 hg7
  refine wp_setFieldAccAt 7 hfit' hf7 hc7 hu7 hk7 hg7 hl8 (RefineCells.lf_bucket _ _) rfl (evalGi find_naugraphBucket (hpB m7 hu7)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m8 hf8 hc8 hu8 hk8 hg8
  refine wp_setFieldAccAt 8 hfit' hf8 hc8 hu8 hk8 hg8 hl8 (RefineCells.lf_workperm _ _) rfl (evalGi find_naugraphWorkperm (hpW m8 hu8)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m9 hf9 hc9 hu9 hk9 hg9
  refine wp_setFieldAccAt 9 hfit' hf9 hc9 hu9 hk9 hg9 hl8 (RefineCells.lf_level _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.level) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m10 hf10 hc10 hu10 hk10 hg10
  refine wp_setFieldAccAt 9 hfit' hf10 hc10 hu10 hk10 hg10 hl8 (RefineCells.lf_m _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.m) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m11 hf11 hc11 hu11 hk11 hg11
  refine wp_setFieldAccAt 10 hfit' hf11 hc11 hu11 hk11 hg11 hl8 (RefineCells.lf_n _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.n) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m12 hf12 hc12 hu12 hk12 hg12
  refine wp_setFieldAccAt 10 hfit' hf12 hc12 hu12 hk12 hg12 hl8 (RefineCells.lf_wlo _ _) rfl (by simp only [Exec.evalExpr, tv]; exact hlo) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m13 hf13 hc13 hu13 hk13 hg13
  refine wp_setFieldAccAt 11 hfit' hf13 hc13 hu13 hk13 hg13 hl8 (RefineCells.lf_wn _ _) rfl (by simp only [Exec.evalExpr, tv]; exact hwn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m14 hf14 hc14 hu14 hk14 hg14
  refine wp_setFieldAccAt 11 hfit' hf14 hc14 hu14 hk14 hg14 hl8 (RefineCells.lf_hint _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.hint) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m15 hf15 hc15 hu15 hk15 hg15
  refine wp_setFieldAccAt 12 hfit' hf15 hc15 hu15 hk15 hg15 hl8 (RefineCells.lf_maxpos _ _) rfl (by simp only [Exec.evalExpr, tv]; exact ht.maxpos) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m16 hf16 hc16 hu16 hk16 hg16
  refine wp_setFieldAccAt 13 hfit' hf16 hc16 hu16 hk16 hg16 hl8 (RefineCells.lf_longcode _ _) rfl (by simp only [Exec.evalExpr]; exact ht.longcode) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ hA
  intro m17 hf17 hc17 hu17 hk17 hg17
  exact hQ m17 hf17 hc17 hu17 hk17 hg17

theorem lval_cellsArgC {le : temp_env} {m : mem} {bR : block} {o : ptrofs}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR o)) :
    Exec.evalLvalue ge empty_env le m cellsArgC = some (bR, oC o, .Full) := by
  simp only [cellsArgC, rDeref, Exec.evalLvalue, Exec.evalExpr, hr, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode refTy = .By_copy from rfl, typeof, fieldR_cells]

/-- `refine_core`'s temporaries after the call of `refine_cells`. -/
abbrev cellsLe (le : temp_env) (c h mp : Nat) : temp_env :=
  PTree.set dense.id.maxpos (.Vint (ir mp)) (PTree.set dense.id.hint (.Vint (ir h))
    (PTree.set dense.id.longcode (.Vlong (lr c)) (PTree.set (idOf 711) (.Vlong (lr c)) le)))

/-- `longcode = refine_cells(&r->cells); hint = r->cells.hint; maxpos = r->cells.maxpos;`,
with the callee's certificate and frame for the continuation. -/
theorem wp_cellsCallC {Q : Post} {le : temp_env}
    {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {lo w split1 split2 : Nat}
    {m : mem} {bR : block}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR Ptrofs.zero)) (hA : L.Apart bR)
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (h12 : split1 < split2) (h2n : split2 < n)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M) (hC : StructOk bR (oC Ptrofs.zero) 14 m)
    (hf : FieldsAtB bR (oC Ptrofs.zero) m (cellsFields L
      { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } lo w))
    (hpa : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M))
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n) {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) (hcap : 2 * n + 2 ≤ L.capB)
    (hQ : ∀ m', let st' := refineNontrivial ctx L.level split1 split2 st
      RefineCells.Cert (Genv.to_senv ge.genv_genv) [.Vptr bR (oC Ptrofs.zero)] m
        (.Vlong (lr st'.longcode)) m' →
      (∃ aw', Mem m' L ctx st' aw') → StInv n L st' → CntList L m' st' →
      Unch m m' (L.writesAt bR) → Alloc.KeepA m m' →
      Hybrid.Footprint.AgreesB m (cellsLocsAt (hmLoc bR (oC Ptrofs.zero)) L n) m' →
      (∃ v : Nat → Lib.Integers.int, ArrayAt m' .Mint32 L.bW 0 (fun i => .Vint (v i)) n) →
      BucketInts n L m' →
      Q.normal E0 empty_env (cellsLe le st'.longcode st'.hint st'.maxpos) m') :
    Wp xi ge dense.fn.refine_core cellsCallC Q empty_env le m := by
  have hfit : intOfZ (Ptrofs.unsigned (oC Ptrofs.zero)) + 112 < 2 ^ 64 := by rw [oC_zero]; decide
  have hpre := pre_cellsAt RefineCells.run_refineNontrivial hfit hA hok hm hi hnc h12 h2n hwsR hwin hw0 hz
    hc hW hB hS hC hf hL hP hPo
  obtain ⟨ins, hread, -⟩ := readAll_cellsAt (st := st) hfit hok hm hc hW hB hS
    (hf (92, .Mint32, .Vint (ir st.hint)) (by simp [cellsFields]))
    (hf (96, .Mint32, .Vint (ir st.maxpos)) (by simp [cellsFields])) hP
  have hwr := written_cellsAt hfit (by have := hok.Mlt; omega) (by have := hok.nlt; omega) hf hread hpa
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.refineCells Ptrofs.zero) (targs := [tptr cellsTy])
    (tres := tlong) (cc := cc_default) _ (NautyVerified.Proofs.RefineCells.funSpecBAt ge)
    NautyVerified.Proofs.RefineCells.refineCells_satisfiesAt rfl ?_ ?_ ?_ rfl ⟨hpre, hwr⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get dense.id.refine_cells (empty_env : env) = none from rfl,
      find_refineCells, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_cellsArgC hr, typeof]
    rfl
  · simp [Genv.find_funct, funct_refineCells]
  rintro t v m' ⟨rfl, hcert⟩
  have hcert' := hcert
  obtain ⟨rfl, hm', hi', -, hcl', lh, lm, hu, hk, hag, hW', hB', hP'⟩ :=
    post_cellsAt RefineCells.run_refineNontrivial RefineCells.refineNontrivial_bounds hfit hA hok hm hi
      hnc h12 h2n hwsR hwin hw0 hz hc hW hB hS hC hf hcert hL hP hPo hcap
  simp only [set_opttemp, seqPost, Post.after, E0_append]
  wp_step
  simp only [temps_gss]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  have h92 : intOfZ (Ptrofs.unsigned (oC Ptrofs.zero)) + 92 < 2 ^ 64 := by rw [oC_zero]; decide
  have h96 : intOfZ (Ptrofs.unsigned (oC Ptrofs.zero)) + 96 < 2 ^ 64 := by rw [oC_zero]; decide
  have hr1 : ∀ c, PTree.get dense.id.«r» (PTree.set dense.id.longcode (.Vlong (lr c))
      (PTree.set (idOf 711) (.Vlong (lr c)) le)) = some (.Vptr bR Ptrofs.zero) := fun c => by
    rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hr
  rw [Exec.evalExpr, eval_cellsArgC (hr1 _)]
  simp only [show typeof cellsArgC = cellsTy from rfl, RefineCells.lf_hint, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode, Mem.loadv, unsigned_addK h92]
  rw [show Mem.load .Mint32 m' bR (zOfInt (intOfZ (Ptrofs.unsigned (oC Ptrofs.zero)) + ((92 : Nat) : Int))) =
    _ from lh]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step
  apply wp_set_eval
  rw [Exec.evalExpr, eval_cellsArgC (by rw [temps_gso _ _ (by decide)]; exact hr1 _)]
  simp only [show typeof cellsArgC = cellsTy from rfl, RefineCells.lf_maxpos, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode, Mem.loadv, unsigned_addK h96]
  rw [show Mem.load .Mint32 m' bR (zOfInt (intOfZ (Ptrofs.unsigned (oC Ptrofs.zero)) + ((96 : Nat) : Int))) =
    _ from lm]
  exact hQ m' hcert' hm' hi' hcl' hu hk hag hW' ⟨hB', hP'⟩

end NautyVerified.Proofs.Refine
