import NautyVerified.Proofs.RefineCore.C.LoopG
import NautyVerified.Proofs.Refine.Finish
import NautyVerified.Logic.ForC
import NautyVerified.Proofs.RefineCore.C.Loads

/-!
# `refine_core`'s end

`wp_finishC`: from the main loop's exit, `longcode = MASH(longcode, *numcells);
zp = r->save;` the 41 zero stores into the scratch (`wp_zeroScratchC`) and
`return CLEANUP(longcode);` return HexGraphIso's `cleanup (mash longcode numcells)`, leave
the scratch zero (`ScratchZero`), write only the scratch (inside `rcLocs`, so the frame
`Agrees mE (rcLocs n L bR)` is kept) and touch no block but `bR`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open Hex.GraphIso.Nauty (RefineSt Ctx)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- `r->save`'s address. -/
abbrev saveOfs : ptrofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88))

theorem unsigned_saveOfs : intOfZ (Ptrofs.unsigned saveOfs) = 88 := by decide

/-- The 41 scratch words are writable. -/
def ScratchW (m : mem) (bR : block) : Prop :=
  ∀ i < 41, Mem.valid_access m .Mint64 bR (zOfInt (88 + 8 * i : Nat)) .Writable

theorem ScratchZero.w {m : mem} {bR : block} (h : ScratchZero m bR) : ScratchW m bR :=
  fun i hi => (h i hi).2

theorem ScratchW.keep {m m' : mem} {bR : block} (h : ScratchW m bR) (hk : Alloc.KeepA m m') :
    ScratchW m' bR := fun i hi =>
  ⟨fun z hz => (hk.keep bR).perm _ _ ((h i hi).1 z hz), (h i hi).2⟩

/-- The first `k` scratch words hold zero bytes. -/
def ScratchZk (m : mem) (bR : block) (k : Nat) : Prop :=
  ∀ i < k, Mem.loadbytes m bR (zOfInt (88 + 8 * i : Nat)) (zOfInt 8) =
    some (encode_val .Mint64 (.Vlong Int64.zero))

/-- The scratch as one written region. -/
abbrev scrLocs (bR : block) : List Hybrid.Footprint.Loc :=
  [⟨bR, Ptrofs.repr (ZArith.BinInt.Z.of_nat 88), 328, true, false⟩]

theorem scrLocs_in {bR : block} (z : Z) (h1 : 88 ≤ intOfZ z) (h2 : intOfZ z < 416) :
    Hybrid.Footprint.InWritten (scrLocs bR) bR z :=
  ⟨_, List.mem_singleton.2 rfl, rfl, rfl, by show _ ≤ intOfZ z; rw [unsigned_88]; exact h1,
    by show intOfZ z < intOfZ (Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88))) + ((328 : Nat) : Int)
       rw [unsigned_88]; omega⟩

theorem cast_zeroLongC {m : mem} :
    Cfrontend.Cop.sem_cast (.Vint (Lib.Integers.Int.repr (zOfInt 0))) tint tlong m =
      some (.Vlong Int64.zero) := rfl

/-- `for (zi = 0; zi < 41; ++zi) zp[zi] = 0;` for `zp = r->save`, in `refine_core`. -/
theorem wp_zeroScratchC {f : function} {Q : Post} {ls : List Hybrid.Footprint.Loc} {bR : block} {le : temp_env}
    {m mE : mem} (hzp : PTree.get dense.id.«zp» le = some (.Vptr bR saveOfs))
    (hs : ScratchW m bR) (hag : Hybrid.Footprint.Agrees mE ls m)
    (hin : ∀ z : Z, 88 ≤ intOfZ z → intOfZ z < 416 → Hybrid.Footprint.InWritten ls bR z)
    (hQ : ∀ le' m', ScratchZk m' bR 41 → ScratchW m' bR → Unch m m' (· = bR) →
      Alloc.KeepA m m' → Hybrid.Footprint.Agrees mE ls m' →
      (∀ x, x ≠ dense.id.«zi» → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi ge f zeroSave Q empty_env le m := by
  let Inv := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    k ≤ 41 ∧ PTree.get dense.id.«zi» le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ dense.id.«zi» → PTree.get x le' = PTree.get x le) ∧
    ScratchZk m' bR k ∧ ScratchW m' bR ∧ Unch m m' (· = bR) ∧ Alloc.KeepA m m' ∧
    Hybrid.Footprint.Agrees mE ls m'
  let Mid := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    k < 41 ∧ PTree.get dense.id.«zi» le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ dense.id.«zi» → PTree.get x le' = PTree.get x le) ∧
    ScratchZk m' bR (k + 1) ∧ ScratchW m' bR ∧ Unch m m' (· = bR) ∧ Alloc.KeepA m m' ∧
    Hybrid.Footprint.Agrees mE ls m'
  refine wp_forLoopC (Inv := Inv) (Mid := Mid) dense.id.«zi» _ rfl _ 41 (by decide) ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, -⟩
    refine ⟨hk, hi, ?_⟩
    simp only [Exec.evalExpr, tv, hi, typeof, cop]
    rw [show Lib.Integers.Int.repr (zOfInt 41) = ir ((41 : Nat) : Int) from rfl,
      ir_lt (a := (k : Int)) (b := ((41 : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp only [Int.ofNat_lt]
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx,
      fun i hi => absurd hi (Nat.not_lt_zero _), hs, Unch.refl _ _, Alloc.KeepA.refl _, hag⟩
  · rintro k le' m' hk ⟨-, hi, ho, hz, hs', hu, hka, hag'⟩
    have hzp' : PTree.get dense.id.«zp» le' = some (.Vptr bR saveOfs) := by
      rw [ho _ (by decide)]; exact hzp
    have hacc := hs' k hk
    obtain ⟨m'', hst⟩ := Mem.valid_access_store m' .Mint64 bR _ (.Vlong Int64.zero) hacc
    have hadr : Ptrofs.unsigned (Ptrofs.add saveOfs (Ptrofs.mul (Ptrofs.repr
        (Cfrontend.Ctypes.sizeof ge.genv_cenv tlong)) (Ptrofs.of_ints (ir k)))) =
        zOfInt ((88 + 8 * k : Nat) : Int) := by
      rw [addr_elem saveOfs (Cfrontend.Ctypes.sizeof ge.genv_cenv tlong) .Mint64 rfl unsigned_saveOfs
        (i := k) (by omega) (by have : csize .Mint64 = 8 := rfl; rw [this]; omega)]
      simp only [elemOfs, show csize .Mint64 = 8 from rfl]
      congr 1
    wp_step; wp_step
    apply wp_assign_eval
    simp only [Exec.evalLvalue, Exec.evalExpr, hzp', tv, hi, typeof, cop, ci, Exec.assignLoc,
      Cfrontend.Ctypes.access_mode, Mem.storev, cast_zeroLongC]
    rw [hadr, hst]
    refine ⟨True.intro, hk, hi, ho, fun i hi' => ?_,
      fun i hi' => Mem.store_valid_access_1 _ _ _ _ _ _ hst _ _ _ _ (hs' i hi'),
      hu.trans (Unch.store hst rfl), hka.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)),
      hag'.store hst fun z h1 h2 => hin z (by rw [intOfZ_zOfInt] at h1; omega)
        (by rw [intOfZ_zOfInt] at h2; have : size_chunk_nat .Mint64 = 8 := rfl; rw [this] at h2; omega)⟩
    by_cases hik : i < k
    · rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr (.inl ?_)))]
      · exact hz i hik
      · change intOfZ _ ≤ intOfZ _
        simp only [intOfZ_add, intOfZ_zOfInt]
        omega
    · obtain rfl : i = k := by omega
      exact Mem.loadbytes_store_same _ _ _ _ _ _ hst
  · rintro k le' m' ⟨hk, hi, ho, rest⟩
    exact ⟨hi, hk, temps_gss _ _ _, fun x hx => by rw [temps_gso _ _ hx, ho x hx], rest⟩
  · rintro le' m' ⟨-, -, ho, hz, hs', hu, hka, hag'⟩
    exact hQ le' m' hz hs' hu hka hag' ho

theorem eval_saveC {bR : block} {le : temp_env} {m : mem}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR Ptrofs.zero)) :
    Exec.evalExpr ge empty_env le m (rFld dense.id.«save» (tarray tlong 16)) =
      some (.Vptr bR saveOfs) := by
  simp only [rFld, rDeref, Exec.evalExpr, hr, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode refTy = .By_copy from rfl, typeof, fieldR_save,
    Exec.derefLoc, show Cfrontend.Ctypes.access_mode (tarray tlong 16) = .By_reference from rfl]

/-- `refine_core`'s end: `MASH(longcode, *numcells)`, the zero scratch and the returned
`CLEANUP(longcode)`. -/
theorem wp_finishC {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} {Q : Post} {le : temp_env}
    {m mE : mem} {st : RefineSt n} (hok : Ok n L)
    (hd : DoneK (KR bR) le m L ctx st) (hs : ScratchW m bR) (hF : FieldsR m bR L n)
    (hag : Hybrid.Footprint.Agrees mE (rcLocs n L bR) m)
    (hQ : ∀ m', ScratchZero m' bR → Unch m m' (· = bR) → Alloc.KeepA m m' →
      Hybrid.Footprint.Agrees mE (rcLocs n L bR) m' → FieldsR m' bR L n →
      Q.ret E0 (.Vint (ir ((Hex.GraphIso.Nauty.mash st.longcode st.numcells % 32767 : Nat) : Int))) m') :
    Wp xi ge dense.fn.refine_core finishC Q empty_env le m := by
  obtain ⟨aw, hm, ht, hk, hi⟩ := hd
  have hnc := hi.ncSmall
  have hnl := hok.nlt
  have hml := mash_lt st.longcode st.numcells
  simp only [finishC, Set.sk]
  wp_step; wp_step; wp_step
  refine wp_mash ht.longcode hi.code (eval_numcellsC hm ht) rfl (by omega) ?_
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_saveC (by rw [temps_gso _ _ (by decide)]; exact hk)]
  simp only [seqPost, Post.after, E0_append]
  wp_step
  refine wp_zeroScratchC (temps_gss _ _ _) hs (Hybrid.Footprint.Agrees.refl m (scrLocs bR))
    scrLocs_in ?_
  intro le' m' hz hs' hu hka hag' ho
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step
  apply wp_return_some_eval
  have hlc : PTree.get dense.id.longcode le' =
      some (.Vlong (lr (Hex.GraphIso.Nauty.mash st.longcode st.numcells : Nat))) := by
    rw [ho _ (by decide), temps_gso _ _ (by decide), temps_gss]
  simp only [Exec.evalExpr, hlc, typeof, cop, dense.fn.refine_core.fn_return_eq,
    show blocks_of_env ge empty_env = [] from rfl, Mem.free_list]
  rw [mods_32767 hml, repr_unsigned_lr (by omega)]
  refine hQ m' (fun i hi => ⟨hz i hi, hs' i hi⟩) hu hka
    (hag.trans (hag'.widen (rcLocs_single (by rw [unsigned_88]; decide) (by rw [unsigned_88]; decide))))
    (hF.agrees hag' ?_)
  rintro z hz ⟨l, hl, -, -, h1, -⟩
  rw [List.mem_singleton] at hl
  subst hl
  dsimp only at h1
  rw [unsigned_88] at h1; omega

end NautyVerified.Proofs.Refine
