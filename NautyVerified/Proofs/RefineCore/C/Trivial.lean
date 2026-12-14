import NautyVerified.Proofs.RefineCore.C.Args
import NautyVerified.Proofs.RefineCore.C.Spec
import NautyVerified.Proofs.Bestcell.Agree

/-!
# `refine_core`'s trivial pass

`trivialC` stores `refine_trivial`'s arguments into `r->triv` (`wp_trivArgsC`) and calls
`refine_trivial(&r->triv)` (`wp_trivCallC`, through `refineTrivial_satisfiesAt` at
`(bR, 328)`), then reloads `hint` from the struct. `wp_trivialCR` is the pass with the
callee's whole post-state for the continuation (the memory `m₁` at the call, its
`RefineTrivial.Cert` and `AgreesB`), for the certificate; `wp_trivialC` is the pass as a
`TrivialPassK` with the loop invariant `XC` (the work arrays, the struct's fields and
callee structs, and `active`'s plain bytes), keeping `KR` (`r = &bR[0]`) and writing only
`L.writesAt bR`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-! ## Frame facts -/

/-- Plain bytes in a block no written region touches stay plain. -/
theorem PlainAt.agrees {m m' : mem} {ls : List Hybrid.Footprint.Loc} {b : block} {o : Z} {len : Nat}
    (hp : PlainAt m b o len) (h : Hybrid.Footprint.Agrees m ls m')
    (hout : ∀ z, ¬ Hybrid.Footprint.InWritten ls b z) : PlainAt m' b o len := by
  obtain ⟨ys, hys⟩ := hp
  refine ⟨ys, ?_⟩
  have hg : ∀ k, Mem.getN k o (PMap.get b m'.mem_contents) = Mem.getN k o (PMap.get b m.mem_contents) :=
    fun k => Mem.getN_exten _ _ _ _ fun z _ => h.outside b z (hout z)
  have hr := Mem.loadbytes_range_perm _ _ _ _ _ hys
  have hr' : Mem.range_perm m' b o (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat len)) .Cur .Readable :=
    fun z hz => by
      have := hr z hz
      unfold Mem.perm at this ⊢
      rw [h.access]
      exact this
  unfold Mem.loadbytes at hys ⊢
  split at hys
  · split
    · rw [hg]; exact hys
    · rename_i hne
      exfalso
      apply hne
      cases hdec : Mem.range_perm_dec m' b o (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat len)) .Cur .Readable with
      | left _ => rfl
      | right hn => exact absurd hr' hn
  · cases hys

theorem StructOk.agrees {b : block} {o : ptrofs} {w : Nat} {m m' : mem} {ls : List Hybrid.Footprint.Loc}
    (h : StructOk b o w m) (ha : Hybrid.Footprint.Agrees m ls m') : StructOk b o w m' := by
  intro i hi
  have := h i hi
  unfold Mem.valid_access Mem.range_perm Mem.perm at this ⊢
  rw [ha.access]; exact this

/-- The struct's fields `[0, 84)` lie outside the written regions. -/
theorem FieldsR.agrees {m m' : mem} {bR : block} {L : Loc} {n : Nat} {ls : List Hybrid.Footprint.Loc}
    (h : FieldsR m bR L n) (ha : Hybrid.Footprint.Agrees m ls m')
    (hout : ∀ z : Z, intOfZ z < 88 → ¬ Hybrid.Footprint.InWritten ls bR z) : FieldsR m' bR L n := by
  have e : ∀ (c : memory_chunk) (k : Nat), k + size_chunk_nat c ≤ 88 →
      Mem.load c m' bR (zOfInt k) = Mem.load c m bR (zOfInt k) := fun c k hk =>
    ha.load_eq fun z _ h2 => hout z (by rw [intOfZ_zOfInt] at h2; omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(e .Mint64 0 (by decide)).trans h0, (e .Mint64 8 (by decide)).trans h1,
    (e .Mint64 16 (by decide)).trans h2, (e .Mint64 24 (by decide)).trans h3,
    (e .Mint64 32 (by decide)).trans h4, (e .Mint64 40 (by decide)).trans h5,
    (e .Mint64 48 (by decide)).trans h6, (e .Mint64 56 (by decide)).trans h7,
    (e .Mint64 64 (by decide)).trans h8, (e .Mint32 72 (by decide)).trans h9,
    (e .Mint32 76 (by decide)).trans h10, (e .Mint32 80 (by decide)).trans h11⟩

theorem oT_zero : intOfZ (Ptrofs.unsigned (oT Ptrofs.zero)) = 328 := by decide
theorem oC_zero : intOfZ (Ptrofs.unsigned (oC Ptrofs.zero)) = 216 := by decide

/-- `refine_trivial`'s regions touch `bR` only at the hint (offset `400`). -/
theorem trivLocs_outR {n : Nat} {L : Loc} {bR : block} (hA : L.Apart bR) (z : Z) (hz : intOfZ z < 88) :
    ¬ Hybrid.Footprint.InWritten (trivLocsAt (hintLoc bR (oT Ptrofs.zero)) L n) bR z := by
  rintro ⟨l, hl, -, hb, h1, -⟩
  simp only [trivLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hA 0 (by decide) hb
  · exact hA 1 (by decide) hb
  · exact hA 2 (by decide) hb
  · exact hA 3 (by decide) hb
  · exact hA 4 (by decide) hb
  · exact hA 5 (by decide) hb
  · have e : intOfZ (Ptrofs.unsigned (Ptrofs.add (oT Ptrofs.zero) (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72)))) = 400 := by
      decide
    simp only [hintLoc] at h1
    rw [e] at h1; omega
  · exact hA 9 (by decide) hb

/-- `refine_trivial`'s regions miss `bR` below `r->triv`'s hint, in particular `r->cells`. -/
theorem trivLocs_outC {n : Nat} {L : Loc} {bR : block} (hA : L.Apart bR) (z : Z)
    (hz : intOfZ z < 328) :
    ¬ Hybrid.Footprint.InWritten (trivLocsAt (hintLoc bR (oT Ptrofs.zero)) L n) bR z := by
  rintro ⟨l, hl, -, hb, h1, -⟩
  simp only [trivLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hA 0 (by decide) hb
  · exact hA 1 (by decide) hb
  · exact hA 2 (by decide) hb
  · exact hA 3 (by decide) hb
  · exact hA 4 (by decide) hb
  · exact hA 5 (by decide) hb
  · have e : intOfZ (Ptrofs.unsigned (Ptrofs.add (oT Ptrofs.zero) (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72)))) = 400 := by
      decide
    simp only [hintLoc] at h1
    rw [e] at h1; omega
  · exact hA 9 (by decide) hb

/-! ## The call -/

theorem lval_trivArgC {le : temp_env} {m : mem} {bR : block} {o : ptrofs}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR o)) :
    Exec.evalLvalue ge empty_env le m trivArgC = some (bR, oT o, .Full) := by
  simp only [trivArgC, rDeref, Exec.evalLvalue, Exec.evalExpr, hr, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode refTy = .By_copy from rfl, typeof, fieldR_triv]

/-- `longcode = refine_trivial(&r->triv); hint = r->triv.hint;`, the callee's post for the
continuation. -/
theorem wp_trivCallC {Q : Post} {le : temp_env} {n : Nat} {L : Loc} {ctx : Ctx n}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} {split1 : Nat} {m : mem} {bR : block}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR Ptrofs.zero))
    (hpre : (trivSpecCAt bR (oT Ptrofs.zero) L ctx st aw split1).pre [.Vptr bR (oT Ptrofs.zero)] m)
    (hQ : ∀ m', (trivSpecCAt bR (oT Ptrofs.zero) L ctx st aw split1).post [.Vptr bR (oT Ptrofs.zero)] m E0
        (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) m' →
      Q.normal E0 empty_env
        (PTree.set dense.id.hint (.Vint (ir (refineTrivial ctx L.level split1 st).hint))
          (PTree.set dense.id.longcode (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode))
            (PTree.set (idOf 709) (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) le))) m') :
    Wp xi ge dense.fn.refine_core trivCallC Q empty_env le m := by
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.refineTrivial Ptrofs.zero) (targs := [tptr trivTy])
    (tres := tlong) (cc := cc_default) _ (trivSpecCAt bR (oT Ptrofs.zero) L ctx st aw split1)
    (refineTrivial_satisfiesAt bR (oT Ptrofs.zero) L ctx st aw split1) rfl ?_ ?_ ?_ rfl hpre ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get dense.id.refine_trivial (empty_env : env) = none from rfl,
      find_refineTrivial, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_trivArgC hr, typeof]
    rfl
  · simp [Genv.find_funct, funct_refineTrivial]
  rintro t v m' hpost
  have hp2 := hpost
  obtain ⟨⟨rfl, rfl, -, -, -, -, lh, -, -⟩, -⟩ := hp2
  simp only [set_opttemp, seqPost, Post.after, E0_append]
  wp_step
  simp only [temps_gss]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step
  apply wp_set_eval
  have hfit : intOfZ (Ptrofs.unsigned (oT Ptrofs.zero)) + 72 < 2 ^ 64 := by rw [oT_zero]; decide
  have hev : Exec.evalExpr ge empty_env
      (PTree.set dense.id.longcode (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode))
        (PTree.set (idOf 709) (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) le)) m'
      (.Efield trivArgC dense.id.hint tint) = some (.Vint (ir (refineTrivial ctx L.level split1 st).hint)) := by
    have hr2 : PTree.get dense.id.«r»
        (PTree.set dense.id.longcode (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode))
          (PTree.set (idOf 709) (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) le)) =
        some (.Vptr bR Ptrofs.zero) := by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hr
    rw [Exec.evalExpr, eval_trivArgC hr2]
    simp only [show typeof trivArgC = trivTy from rfl, fieldT_hintAt, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode, Mem.loadv, unsigned_addK hfit]
    exact lh
  rw [hev]
  exact hQ m' hpost

/-! ## The pass -/

/-- `r` holds `&bR[0]`. -/
def KR (bR : block) (le : temp_env) : Prop := PTree.get dense.id.«r» le = some (.Vptr bR Ptrofs.zero)

/-- `refine_core`'s loop invariant on memory: the list of cells and the work arrays, the
callee structs `r->triv` and `r->cells` writable, `active`'s plain bytes and the struct's
fields. -/
structure XC (n : Nat) (L : Loc) (bR : block) (m : mem) (st : RefineSt n) : Prop where
  cnt : CntList L m st
  bk : BucketInts n L m
  wp : ∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (v i)) n
  sT : StructOk bR (oT Ptrofs.zero) 11 m
  sC : StructOk bR (oC Ptrofs.zero) 14 m
  act : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M)
  fields : FieldsR m bR L n

/-- `refine_core`'s temporaries after the trivial pass. -/
abbrev trivLe (le : temp_env) (c h : Nat) : temp_env :=
  PTree.set dense.id.hint (.Vint (ir h))
    (PTree.set dense.id.longcode (.Vlong (lr c)) (PTree.set (idOf 709) (.Vlong (lr c)) le))

theorem FieldsR.unch {m m' : mem} {bR : block} {L : Loc} {n : Nat} {S : block → Prop}
    (h : FieldsR m bR L n) (hu : Unch m m' S) (hn : ¬ S bR) : FieldsR m' bR L n := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(hu.load _ _ _ hn).trans h0, (hu.load _ _ _ hn).trans h1, (hu.load _ _ _ hn).trans h2,
    (hu.load _ _ _ hn).trans h3, (hu.load _ _ _ hn).trans h4, (hu.load _ _ _ hn).trans h5,
    (hu.load _ _ _ hn).trans h6, (hu.load _ _ _ hn).trans h7, (hu.load _ _ _ hn).trans h8,
    (hu.load _ _ _ hn).trans h9, (hu.load _ _ _ hn).trans h10, (hu.load _ _ _ hn).trans h11⟩

/-- `DELELEMENT(active, …)` keeps `XC`. -/
theorem xc_okP {n : Nat} {L : Loc} {bR : block} (hok : Ok n L) (hA : L.Apart bR) :
    XOkP (n := n) L (XC n L bR) := by
  refine ⟨fun {m m' st st'} hx hu hpl hp => ?_⟩
  have d := hok.distinct
  have aR : L.ba ≠ bR := hA 5 (by decide)
  obtain ⟨⟨bv, hbv⟩, ⟨pv, hpv⟩⟩ := hx.bk
  obtain ⟨wv, hwv⟩ := hx.wp
  exact ⟨(cntList_xok hok).act hx.cnt hu hp,
    ⟨⟨bv, hbv.unch hu (Ne.symm (pw_ne d 5 9 (by decide) (by simp [Loc.blocks])))⟩,
      ⟨pv, hpv.unch hu (Ne.symm (pw_ne d 5 9 (by decide) (by simp [Loc.blocks])))⟩⟩,
    ⟨wv, hwv.unch hu (Ne.symm (pw_ne d 5 7 (by decide) (by simp [Loc.blocks])))⟩,
    hx.sT.unch hu (Ne.symm aR), hx.sC.unch hu (Ne.symm aR), hpl _ _ hx.act,
    hx.fields.unch hu (Ne.symm aR)⟩

/-- The trivial pass, with the callee's post-state for the continuation: `m₁` is the memory
at the call (after the stores into `r->triv`). -/
theorem wp_trivialCR {Q : Post} {le : temp_env} {n : Nat} {L : Loc} {ctx : Ctx n}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} {split1 : Nat} {m : mem} {bR : block}
    (hok : Ok n L) (hA : L.Apart bR) (hr : KR bR le) (hm : Mem m L ctx st aw) (ht : TmpC le L st)
    (hi : StInv n L st) (hcode : st.longcode < 32768) (hnc : st.numcells < n)
    (hs1 : PTree.get dense.id.split1 le = some (.Vint (ir split1))) (hsp : split1 < n)
    (hx : CntList L m st) (hbk : BucketInts n L m) (hsT : StructOk bR (oT Ptrofs.zero) 11 m)
    (hpa : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M))
    (hQ : ∀ m₁ m', Unch m m₁ (· = bR) → Alloc.KeepA m m₁ →
      Hybrid.Footprint.Agrees m [⟨bR, oT Ptrofs.zero, 88, true, false⟩] m₁ →
      FieldsAtB bR (oT Ptrofs.zero) m₁ (trivFields L st split1) →
      (trivSpecCAt bR (oT Ptrofs.zero) L ctx st aw split1).post [.Vptr bR (oT Ptrofs.zero)] m₁ E0
        (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) m' →
      Q.normal E0 empty_env (trivLe le (refineTrivial ctx L.level split1 st).longcode
        (refineTrivial ctx L.level split1 st).hint) m') :
    Wp xi ge dense.fn.refine_core trivialC Q empty_env le m := by
  have hfit : intOfZ (Ptrofs.unsigned (oT Ptrofs.zero)) + 88 < 2 ^ 64 := by rw [oT_zero]; decide
  have hBR : L.bB ≠ bR := hA 9 (by decide)
  have hCR : L.bc ≠ bR := hA 4 (by decide)
  refine wp_trivArgsC ht hr hfit hs1
    (fun m' hu => (hm.unchAt hok hA hu).dB.ptr (by have := hok.capB; omega)) hsT ?_
  intro m1 hf1 hc1 hu1 hk1 hg1
  have hm1 := hm.unchAt hok hA hu1
  have hx1 : CntList L m1 st := by
    obtain ⟨⟨v, hv, hiv, hl⟩, ⟨pv', hpv', hpo⟩, hcap⟩ := hx
    exact ⟨⟨v, hv.unch hu1 hCR, hiv, hl⟩, ⟨pv', hpv'.unch hu1 hBR, hpo⟩, hcap⟩
  have hbk1 : BucketInts n L m1 := by
    obtain ⟨⟨lv, hlv⟩, ⟨pv, hpv⟩⟩ := hbk
    exact ⟨⟨lv, hlv.unch hu1 hBR⟩, ⟨pv, hpv.unch hu1 hBR⟩⟩
  have hpa1 : PlainAt m1 L.ba (Ptrofs.unsigned L.aofs) (8 * L.M) :=
    hpa.agrees hg1 <| by
      rintro z ⟨l, hl, -, hb, -⟩
      rw [List.mem_singleton] at hl
      subst hl
      exact hA 5 (by decide) hb.symm
  exact wp_trivCallC hr ⟨⟨rfl, hfit, hA, hf1, hc1, hok, hm1, hi, hnc, hsp, hx1, hbk1⟩, hcode, hpa1⟩
    fun m' hp => hQ m1 m' hu1 hk1 hg1 hf1 hp

/-- `refine_core`'s trivial pass is HexGraphIso's `refineTrivial`, keeps `XC` and `KR`, and
writes only `refine`'s blocks and the struct. -/
theorem wp_trivialC {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} (hok : Ok n L) (hA : L.Apart bR) :
    TrivialPassK xi dense.fn.refine_core trivialC L ctx (XC n L bR) (KR bR) (L.writesAt bR) := by
  intro Q le m st aw split1 m₀ st₀ hm ht hk hi hcode hnc hs1 hsp hIS hQ
  have hx := hIS.xok (xc_okP hok hA)
  refine wp_trivialCR hok hA hk hm ht hi hcode hnc hs1 hsp hx.cnt hx.bk hx.sT hx.act ?_
  intro m1 m' hu1 hk1 hg1 _ hpost
  obtain ⟨⟨-, -, ⟨aw', hm'⟩, hi', hx', hbk', -, hu, hkA⟩, -, hag⟩ := hpost
  have nW : ¬ (L.writesC L.bW ∨ L.bW = bR) := fun h => h.elim (notWC hok).1 (hA 7 (by decide))
  have hout1 : ∀ z : Z, intOfZ z < 88 →
      ¬ Hybrid.Footprint.InWritten [⟨bR, oT Ptrofs.zero, 88, true, false⟩] bR z :=
    by
      rintro z hz ⟨l, hl, -, -, h1, -⟩
      rw [List.mem_singleton] at hl
      subst hl
      dsimp only at h1
      rw [oT_zero] at h1; omega
  obtain ⟨wv, hwv⟩ := hx.wp
  refine hQ _ m' ⟨aw', hm', ?_, ?_, hi'⟩ ⟨hx', hbk', ⟨wv, (hwv.unch hu1 (hA 7 (by decide))).unch hu nW⟩,
    hx.sT.keep ((hk1.trans hkA).keep bR), ((hx.sC.agrees hg1).keep (hkA.keep bR)),
    hx.act.agrees hg1 (by
      rintro z ⟨l, hl, -, hb, -⟩
      rw [List.mem_singleton] at hl
      subst hl
      exact hA 5 (by decide) hb.symm) |>.agreesB hag,
    (hx.fields.agrees hg1 hout1).agrees hag.1 (trivLocs_outR hA)⟩
    ((hu1.mono fun _ h => .inr h).trans (hu.mono fun _ h => h.elim (fun h => .inl (L.writesC_writes h)) .inr))
    (hk1.trans hkA)
  · refine ht.update (fun x hx => ?_) (by rw [temps_gso _ _ (by decide), temps_gss])
      (temps_gss _ _ _) (by
        rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
          refineTrivial_maxpos]
        exact ht.maxpos)
    simp only [args, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [temps_gso]
  · show PTree.get dense.id.«r» _ = _
    rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]
    exact hk

end NautyVerified.Proofs.Refine
