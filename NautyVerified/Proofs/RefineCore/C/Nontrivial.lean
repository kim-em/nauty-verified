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

theorem FieldsR.unch {m m' : mem} {bR : block} {L : Loc} {n : Nat} {S : block → Prop}
    (h : FieldsR m bR L n) (hu : Unch m m' S) (hn : ¬ S bR) : FieldsR m' bR L n := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(hu.load _ _ _ hn).trans h0, (hu.load _ _ _ hn).trans h1, (hu.load _ _ _ hn).trans h2,
    (hu.load _ _ _ hn).trans h3, (hu.load _ _ _ hn).trans h4, (hu.load _ _ _ hn).trans h5,
    (hu.load _ _ _ hn).trans h6, (hu.load _ _ _ hn).trans h7, (hu.load _ _ _ hn).trans h8,
    (hu.load _ _ _ hn).trans h9, (hu.load _ _ _ hn).trans h10, (hu.load _ _ _ hn).trans h11⟩

/-- `refine_cells`'s regions touch `bR` only at `hint`, `maxpos` (offset `308`). -/
theorem cellsLocs_outR {n : Nat} {L : Loc} {bR : block} (hA : L.Apart bR) (z : Z) (hz : intOfZ z < 88) :
    ¬ Hybrid.Footprint.InWritten (cellsLocsAt (hmLoc bR (oC Ptrofs.zero)) L n) bR z := by
  rintro ⟨l, hl, -, hb, h1, -⟩
  simp only [cellsLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hA 0 (by decide) hb
  · exact hA 1 (by decide) hb
  · exact hA 2 (by decide) hb
  · exact hA 3 (by decide) hb
  · exact hA 4 (by decide) hb
  · exact hA 5 (by decide) hb
  · exact hA 8 (by decide) hb
  · exact hA 9 (by decide) hb
  · exact hA 7 (by decide) hb
  · have e : intOfZ (Ptrofs.unsigned (Ptrofs.add (oC Ptrofs.zero) (Ptrofs.repr (ZArith.BinInt.Z.of_nat 92)))) = 308 := by
      decide
    simp only [hmLoc] at h1
    rw [e] at h1; omega
  · exact hA 9 (by decide) hb

/-- `refine_core`'s nontrivial pass is HexGraphIso's `refineNontrivial`, keeps `XC` and `KR`,
and writes only `refine`'s blocks and the struct. -/
theorem wp_nontrivialC {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} (hok : Ok n L)
    (hA : L.Apart bR) (hcS : L.M ≤ L.capS) :
    NontrivialPassK xi dense.fn.refine_core nontrivialC L ctx (XC n L bR) (KR bR) (L.writesAt bR) := by
  intro Q le m st aw split1 split2 hm ht hk hi hnc hs1 hs2 h12 hse h2n hx hQ
  have d := hok.wd
  have D := hok.distinct
  have hn := hok.nlt
  have hnM := hok.nM
  have hMl := hok.Mlt
  have hM1 := hok.M1
  have hso := hi.ok
  have hlabs : ∀ i < n, st.lab[i]! < n := fun i hi' => hso.labOk i (by rw [hso.labSize]; exact hi')
  have nSR : L.bS ≠ bR := hA 8 (by decide)
  -- EMPTYSET(workset, m)
  obtain ⟨v0, hv0⟩ := malloced_array (hm.dS.mal (by omega)) .Mint64 8 rfl rfl L.M
    (Nat.mul_le_mul_left 8 hcS)
  have hwsp := hm.dS.ptr (by omega)
  wp_step
  refine NautyVerified.Proofs.Set.wp_emptySetG (g := dense.id.«naugraph:workset») (mv := dense.id.m) (es := dense.id.es_)
    (tmp := idOf 710) (by decide) rfl find_naugraphWorkset hwsp (Ne.symm d.bS_g2) hv0 hM1 (by omega)
    ht.m ?_
  intro le1 m1 hw1 hu1 _ hk1 _ g1
  have hm1 : Mem m1 L ctx st aw := by
    obtain ⟨cv, hcv⟩ := hm.cnt
    exact hm.frame hok (hu1.mono fun z hz => .inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))
      (Keep.unch hu1 d.bW_bS) hk1 (Keep.unch hu1 (Ne.symm d.bS_bB)) (hm.lab.unch hu1 d.bl_bS)
      (hm.ptn.unch hu1 d.bp_bS) (hm.nc.unch hu1 d.bn_bS) (hm.act.unch hu1 d.ba_bS) hm.actRep
      ⟨cv, hcv.unch hu1 d.bc_bS⟩
  have ht1 : TmpC le1 L st := ht.away [dense.id.es_, idOf 710] (by decide) fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    exact g1 z hz.1 hz.2
  have hwsp1 : Mem.load .Mint64 m1 Block.naugraphWorkset (zOfInt 0) =
      some (.Vptr L.bS Ptrofs.zero) := by rw [hu1.load _ _ _ (Ne.symm d.bS_g2)]; exact hwsp
  wp_step
  refine wp_fillWS (lab := st.lab) hok (by rw [g1 _ (by decide) (by decide)]; exact hs1)
    (by rw [g1 _ (by decide) (by decide)]; exact hs2) ht1.lab hm1.lab hlabs (by omega) h2n hw1
    (NautyVerified.Proofs.Set.setRep_zero hnM) hwsp1 hm1.bit ?_
  intro le2 m2 w2 hw2 hr2 hu2 hk2 g2
  have hm2 : Mem m2 L ctx st aw := by
    obtain ⟨cv, hcv⟩ := hm1.cnt
    exact hm1.frame hok (hu2.mono fun z hz => .inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))
      (Keep.unch hu2 d.bW_bS) (hk2 L.bS) (Keep.unch hu2 (Ne.symm d.bS_bB)) (hm1.lab.unch hu2 d.bl_bS)
      (hm1.ptn.unch hu2 d.bp_bS) (hm1.nc.unch hu2 d.bn_bS) (hm1.act.unch hu2 d.ba_bS) hm1.actRep
      ⟨cv, hcv.unch hu2 d.bc_bS⟩
  have ht2 : TmpC le2 L st := ht1.temps fun x hx => g2 x (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide)
  have hwsp2 : Mem.load .Mint64 m2 Block.naugraphWorkset (zOfInt 0) =
      some (.Vptr L.bS Ptrofs.zero) := by rw [hu2.load _ _ _ (Ne.symm d.bS_g2)]; exact hwsp1
  have hu12 : Unch m m2 (· = L.bS) := hu1.trans hu2
  -- the splitter's word window
  dsimp only
  refine wp_windowThen hwsp2 hw2 (by omega) ht2.m
    (worksetOf_words_ne (Nat.le_of_lt h12) (hlabs split1 (by omega)) hr2) ?_
  intro lo w hwin hw0 hz le2' hlo hwn gw
  have ht2' : TmpC le2' L st := ht2.temps fun x hx => gw x (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide) (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide)
  have gs : ∀ z, z ≠ dense.id.i → z ≠ dense.id.es_ → z ≠ idOf 710 → z ≠ dense.id.wlo →
      z ≠ dense.id.wn → PTree.get z le2' = PTree.get z le := fun z h1 h2 h3 h4 h5 => by
    rw [gw z h4 h5, g2 z h1, g1 z h2 h3]
  -- MASH(longcode, split2 - split1 + 1)
  wp_step; wp_step; wp_step
  refine wp_mash ht2'.longcode hi.code (i := split2 - split1 + 1) ?_ rfl (by omega) ?_
  · simp only [Exec.evalExpr, typeof, cop]
    rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide),
      gs _ (by decide) (by decide) (by decide) (by decide) (by decide), hs1, hs2]
    simp only [cop, ir_sub, ir_add]
    congr 3; omega
  have ht3 := ht2'.setCode (Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1))
  have hr3 : PTree.get dense.id.«r» (PTree.set dense.id.longcode
      (.Vlong (lr (Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1)))) le2') =
      some (.Vptr bR Ptrofs.zero) := by
    rw [temps_gso _ _ (by decide), gs _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hk
  simp only [seqPost, Post.after, E0_append]
  -- the work arrays at the call
  obtain ⟨⟨v, hv, hiv, hl⟩, ⟨pv0, hpv0, hpo0⟩, hcap⟩ := hx.cnt
  obtain ⟨⟨bv, hbv⟩, ⟨pv, hpv⟩⟩ := hx.bk
  obtain ⟨wv, hwv⟩ := hx.wp
  let cvi : Nat → Lib.Integers.int := fun j => Classical.choose (hiv j)
  have hcvi : ∀ j, v j = .Vint (cvi j) := fun j => Classical.choose_spec (hiv j)
  have hcv : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cvi i)) n := hv.congr fun i _ => hcvi i
  have hL : CellList.ListOk (cntOf cvi) st.ptn L.level n :=
    CellList.Seg.congr hl (fun j _ _ => by
      simp only [cntOf, hcvi j, dec]
      split <;> omega) fun _ _ _ => rfl
  have hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n := by
    intro c hc hs
    show ∃ e : Nat, val.Vint (pv c) = _ ∧ _
    rw [show val.Vint (pv c) = pv0 c from
      Option.some.inj ((hpv.load c hc).symm.trans (hpv0.load c hc))]
    exact hpo0 c hc hs
  have hBS : L.bB ≠ L.bS := Ne.symm d.bS_bB
  have hpa2 := PlainAt.unch hu12 (Ne.symm (Ne.symm d.ba_bS)) _ _ hx.act
  refine wp_cellsArgsC ht3 hr3 (by rw [oC_zero]; decide) (by rw [temps_gso _ _ (by decide)]; exact hlo)
    (by rw [temps_gso _ _ (by decide)]; exact hwn)
    (fun m' hu => by rw [hu.load _ _ _ (show Block.naugraphWorkset ≠ bR from hA 12 (by decide))]; exact hwsp2)
    (fun m' hu => (hm2.unchAt hok hA hu).dB.ptr (by have := hok.capB; omega))
    (fun m' hu => (hm2.unchAt hok hA hu).dW.ptr (by have := hok.capW; omega))
    (hx.sC.unch hu12 (Ne.symm nSR)) ?_
  intro m4 hf4 hc4 hu4 hk4 hg4
  have hpa4 : PlainAt m4 L.ba (Ptrofs.unsigned L.aofs) (8 * L.M) := hpa2.agrees hg4 <| by
    rintro z ⟨l, hl, -, hb, -⟩
    rw [List.mem_singleton] at hl
    subst hl
    exact hA 5 (by decide) hb.symm
  have hcR : L.bc ≠ bR := hA 4 (by decide)
  have hWR : L.bW ≠ bR := hA 7 (by decide)
  have hBR : L.bB ≠ bR := hA 9 (by decide)
  refine wp_cellsCallC hr3 hA hok (hm2.unchAt hok hA hu4) hi hnc h12 h2n hr2 hwin hw0 hz
    ((hcv.unch hu12 d.bc_bS).unch hu4 hcR) ((hwv.unch hu12 d.bW_bS).unch hu4 hWR)
    ((hbv.unch hu12 hBS).unch hu4 hBR) (hw2.unch hu4 nSR) hc4 hf4 hpa4 hL
    ((hpv.unch hu12 hBS).unch hu4 hBR) hPo hcap ?_
  intro m' _ hcert hm' hi' hcl' hu hkA hag hW' hBk'
  obtain ⟨aw', hm'⟩ := hm'
  have hout4 : ∀ z : Z, intOfZ z < 88 →
      ¬ Hybrid.Footprint.InWritten [⟨bR, oC Ptrofs.zero, 112, true, false⟩] bR z := by
    rintro z hz ⟨l, hl, -, -, h1, -⟩
    rw [List.mem_singleton] at hl
    subst hl
    dsimp only at h1
    rw [oC_zero] at h1; omega
  refine hQ _ m' ⟨aw', hm', ?_, ?_, hi'⟩
    ⟨hcl', hBk', hW',
      (((hx.sT.unch hu12 (Ne.symm nSR)).agrees hg4).keep (hkA.keep bR)),
      hc4.keep (hkA.keep bR),
      hpa4.agreesB hag,
      (((hx.fields.unch hu12 (Ne.symm nSR)).agrees hg4 hout4).agrees hag.1 (cellsLocs_outR hA))⟩
    (((hu12.mono fun z hz => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))).trans
      (hu4.mono fun _ h => .inr h)).trans hu)
    ((((Alloc.KeepA.of_keep hu1 hk1).trans hk2).trans hk4).trans hkA)
  · refine ht3.update (fun x hx => ?_) (by
        rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss])
      (by rw [temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _)
    simp only [args, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [temps_gso]
  · show PTree.get dense.id.«r» _ = _
    rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
      temps_gso _ _ (by decide)]
    exact hr3

end NautyVerified.Proofs.Refine
