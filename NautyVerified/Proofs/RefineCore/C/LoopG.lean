import NautyVerified.Proofs.RefineCore.C.GhostStep
import NautyVerified.Proofs.RefineCore.C.LoopE
import NautyVerified.Proofs.RefineCore.C.Main

/-!
# `refine_core`'s main loop on the ghost

`wp_mainLoopCG`: `refine_core`'s main loop, from memory `m` holding the model state `s₀`
(`Ghost`, with the model's invariant `RefineCore.Inv`), leaves memory holding the model's
loop result: `RefineCore.loop (parOf n L) (4n + 8) s₀ = some s'` with `Ghost … s' …`, where
`s'` holds HexGraphIso's `refineLoop`. Its writes since `mE` stay inside `refine_core`'s
regions `rcLocs` (`Footprint.Agrees`, for the certificate).

The loop invariant is `XG`: `XC`, the frame since `mE`, and a model state `s` in memory with
model fuel `F` above `refineFuel` whose model loop is the entry state's. Each pass rebuilds
the ghost from the iteration's start (`IterStart.x`, `ghost_mid`), not through `XOkP`; the
model's step is the pass on the state after `DELELEMENT` and `MASH` (`RefineCore.step_eq`).
The nontrivial pass is `wp_nontrivialC` with the byte-level frames (`wp_emptySetGA`,
`wp_fillWSA`) and the window's end words (`wp_windowThenG`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open Hex.GraphIso.Nauty
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Alloc (Keep malloced_array)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- `wp_windowThen`, whose continuation also knows the window's end words are nonzero. -/
theorem wp_windowThenG {f : function} {Q : Post} {le : temp_env} {m : mem} {bS : block}
    {wsw : Nat → Lib.Integers.int64} {M : Nat} {rest : statement}
    (hwp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr bS Ptrofs.zero))
    (hwsA : ArrayAt m .Mint64 bS 0 (longs wsw) M) (hM : M < 2147483648)
    (hmv : PTree.get dense.id.m le = some (.Vint (ir M)))
    (hne : ∃ j < M, bv64 (wsw j) ≠ bv64 (lr 0))
    (hQ : ∀ lo w, lo + w ≤ M → 0 < w → (∀ j < M, (j < lo ∨ lo + w ≤ j) → bv64 (wsw j) = 0) →
      bv64 (wsw lo) ≠ 0 → bv64 (wsw (lo + w - 1)) ≠ 0 →
      ∀ le', PTree.get dense.id.wlo le' = some (.Vint (ir lo)) →
        PTree.get dense.id.wn le' = some (.Vint (ir w)) →
        (∀ z, z ≠ dense.id.wlo → z ≠ dense.id.wn → PTree.get z le' = PTree.get z le) →
        Wp xi ge f rest Q empty_env le' m) :
    Wp xi ge f (windowThen rest) Q empty_env le m := by
  obtain ⟨lo, hi, hlh, hhM, hslo, shi, glo, ghi⟩ := window_exists hne
  have nwm : dense.id.wn ≠ dense.id.m := by decide
  have nlw : dense.id.wlo ≠ dense.id.wn := by decide
  have nlm : dense.id.wlo ≠ dense.id.m := by decide
  have z0 : bv64 (lr 0) = 0 := rfl
  simp only [windowThen]
  wp_step
  refine wp_scanLo hwp hwsA hM (by omega) hslo glo ?_
  intro le1 h1 o1
  wp_step
  refine wp_scanHi hwp hwsA hM nwm (by rw [o1 _ nlm.symm]; exact hmv) (by omega) hhM shi ghi ?_
  · intro le2 h2 o2
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, h2, show PTree.get dense.id.wlo le2 = some (.Vint (ir lo)) by
      rw [o2 _ nlw]; exact h1, typeof, cop, ir_sub]
    refine hQ lo (hi - lo) (by omega) (by omega) (fun j hj h => ?_) (by rw [← z0]; exact hslo)
      (by rw [show lo + (hi - lo) - 1 = hi - 1 by omega, ← z0]; exact shi) _ ?_ ?_ ?_
    · rcases h with h | h
      · rw [← z0]; exact glo j h
      · rw [← z0]; exact ghi j (by omega) hj
    · rw [temps_gso _ _ nlw, o2 _ nlw]; exact h1
    · rw [temps_gss]; congr 3; omega
    · intro z hz1 hz2
      rw [temps_gso _ _ hz2, o2 _ hz2, o1 _ hz1]

/-- `refine_core`'s loop invariant with the ghost: `XC`, the writes since `mE` inside
`refine_core`'s regions, and a model state `s` in memory, holding `st`, with model fuel `F`
above `refineFuel st`, whose model loop is the model loop from `sI` with fuel `4n + 8`. -/
structure XG (n : Nat) (L : Loc) (bR : block) (mE : mem) (sI : RefineCore.St) (m : mem)
    (st : RefineSt n) : Prop where
  xc : XC n L bR m st
  ag : Hybrid.Footprint.Agrees mE (rcLocs n L bR) m
  /-- `workset` holds plain bytes (for the certificate's contents). -/
  ws : PlainAt m L.bS (Ptrofs.unsigned Ptrofs.zero) (8 * L.M)
  ghost : ∃ s F, Ghost n L s st m ∧ RefineCore.Inv (parOf n L) L.level s st ∧ refineFuel st < F ∧
    RefineCore.loop (parOf n L) (4 * n + 8) sI = RefineCore.loop (parOf n L) F s

/-- The iteration's start for `XC`. -/
theorem IterStart.xc {n : Nat} {L : Loc} {bR : block} {mE : mem} {sI : RefineCore.St} {m₀ m : mem}
    {st₀ st : RefineSt n} {split1 : Nat} (h : IterStart L (XG n L bR mE sI) m₀ st₀ split1 m st) :
    IterStart L (XC n L bR) m₀ st₀ split1 m st :=
  ⟨h.x.xc, h.nc, h.pick, h.st_eq, h.unch, h.keep, h.plain, h.agrees⟩

/-- `refine_core`'s trivial pass on the ghost. -/
theorem wp_trivialCG {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} {mE : mem} {sI : RefineCore.St}
    (hok : Ok n L) (hA : L.Apart bR) :
    TrivialPassKE xi dense.fn.refine_core trivialC L ctx (XG n L bR mE sI) (KR bR) (L.writesAt bR) := by
  intro Q le m st aw split1 m₀ st₀ hm ht hk hi hcode hnc hs1 hsp hse hIS hQ
  have hx := hIS.xc.xok (xc_okP hok hA)
  obtain ⟨s₀, F₀, hg0, hi0, hF0, hl0⟩ := hIS.x.ghost
  obtain ⟨hgm, him⟩ := ghost_mid hok hg0 hi0 hIS.st_eq hIS.unch hm
  have G := glob_of hok hm
  have hptn : st.ptn = st₀.ptn := by rw [hIS.st_eq]
  have hse0 : split1 = cellEnd st₀.ptn L.level split1 := by rw [← hptn]; exact hse
  have hstep : RefineCore.step (parOf n L) split1 s₀ = RefineCore.trivial (parOf n L) split1
      (RefineCore.midSt s₀ split1 (cellEnd st₀.ptn L.level split1)) := by
    rw [RefineCore.step_eq G hi0 hsp, ite_eq_left hse0]
  have hrs : refineStep ctx L.level split1 st₀ = refineTrivial ctx L.level split1 st := by
    rw [RefineCore.refineStep_eq, ite_eq_left hse0, hIS.st_eq]
  refine wp_trivialCR hok hA hk hm ht hi hcode hnc hs1 hsp hx.cnt hx.bk hx.sT hx.act ?_
  intro m1 m' hu1 hk1 hg1 hf1 hpost
  have hpost' := hpost
  obtain ⟨⟨-, -, ⟨aw', hm'⟩, hi', hx', hbk', -, hu, hkA⟩, hcert, hag⟩ := hpost'
  have hfit : intOfZ (Ptrofs.unsigned (oT Ptrofs.zero)) + 88 < 2 ^ 64 := by rw [oT_zero]; decide
  have hgm1 := hgm.unch hu1 (hA 5 (by decide)) (hA 4 (by decide)) (hA 9 (by decide))
    (hA 7 (by decide)) (hA 8 (by decide))
  obtain ⟨s', hs', hi'', hg', -, -⟩ := ghost_trivial hfit hok hA (hm.unchAt hok hA hu1) hsp hnc hcode
    (hx.sT.keep (hk1.keep bR)) hf1 hgm1 him hcert hag.1
  obtain ⟨F', hF', hl'⟩ := RefineCore.loop_fuel_next G hi0 hIS.nc hIS.pick hF0 (hstep.trans hs')
  rw [hrs] at hF'
  have hagE : Hybrid.Footprint.Agrees mE (rcLocs n L bR) m' :=
    ((hIS.x.ag.trans (hIS.agrees.1.widen rcLocs_act)).trans
      (hg1.widen (rcLocs_single (by rw [oT_zero]; decide) (by rw [oT_zero]; decide)))).trans
      (hag.1.widen rcLocs_triv)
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
  refine hQ _ m' ⟨aw', hm', ?_, ?_, hi'⟩ ⟨⟨hx', hbk', ⟨wv, (hwv.unch hu1 (hA 7 (by decide))).unch hu nW⟩,
    hx.sT.keep ((hk1.trans hkA).keep bR), ((hx.sC.agrees hg1).keep (hkA.keep bR)),
    hx.act.agrees hg1 (by
      rintro z ⟨l, hl, -, hb, -⟩
      rw [List.mem_singleton] at hl
      subst hl
      exact hA 5 (by decide) hb.symm) |>.agreesB hag,
    (hx.fields.agrees hg1 hout1).agrees hag.1 (trivLocs_outR hA)⟩, hagE,
    (PlainAt.unch hu1 (hA 8 (by decide)) _ _ (hIS.x.ws.agreesB hIS.agrees)).agreesB hag,
    s', F', hg', hi'', hF', hl0.trans hl'⟩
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

/-- `refine_core`'s nontrivial pass on the ghost, with the byte-level frames. -/
theorem wp_nontrivialCG {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} {mE : mem}
    {sI : RefineCore.St} (hok : Ok n L) (hA : L.Apart bR) (hcS : L.M ≤ L.capS)
    (hsym : GSymm ctx) :
    NontrivialPassK xi dense.fn.refine_core nontrivialC L ctx (XG n L bR mE sI) (KR bR)
      (L.writesAt bR) := by
  intro Q le m st aw split1 split2 m₀ st₀ hm ht hk hi hnc hs1 hs2 h12 hse h2n hIS hQ
  have hx := hIS.xc.xok (xc_okP hok hA)
  obtain ⟨s₀, F₀, hg0, hi0, hF0, hl0⟩ := hIS.x.ghost
  obtain ⟨hgm, him⟩ := ghost_mid hok hg0 hi0 hIS.st_eq hIS.unch hm
  have G := glob_of hok hm
  have hptn : st.ptn = st₀.ptn := by rw [hIS.st_eq]
  have hsp : split1 < n := by omega
  have hne0 : ¬ split1 = cellEnd st₀.ptn L.level split1 := by rw [← hptn, ← hse]; omega
  have hstep : RefineCore.step (parOf n L) split1 s₀ = RefineCore.nontrivial (parOf n L) split1 split2
      (RefineCore.midSt s₀ split1 (cellEnd st₀.ptn L.level split1)) := by
    rw [RefineCore.step_eq G hi0 hsp, ite_eq_right hne0, hse, hptn]
  have hrs : refineStep ctx L.level split1 st₀ = refineNontrivial ctx L.level split1 split2 st := by
    rw [RefineCore.refineStep_eq, ite_eq_right hne0, hIS.st_eq, hse, hptn]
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
  refine NautyVerified.Proofs.Set.wp_emptySetGA (g := dense.id.«naugraph:workset») (mv := dense.id.m) (es := dense.id.es_)
    (tmp := idOf 710) (by decide) rfl find_naugraphWorkset hwsp (Ne.symm d.bS_g2) hv0 hM1 (by omega)
    ht.m (Hybrid.Footprint.AgreesB.refl m (rcLocs n L bR))
    (by rw [unsigned_zero_int, Int.zero_add]; exact rcLocs_ws) ?_
  intro le1 m1 hw1 hu1 _ hk1 _ hagA1 g1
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
  refine wp_fillWSA (lab := st.lab) hok (by rw [g1 _ (by decide) (by decide)]; exact hs1)
    (by rw [g1 _ (by decide) (by decide)]; exact hs2) ht1.lab hm1.lab hlabs (by omega) h2n hw1
    (NautyVerified.Proofs.Set.setRep_zero hnM) hwsp1 hm1.bit hagA1 rcLocs_ws ?_
  intro le2 m2 w2 hw2 hr2 hu2 hk2 hagA2 g2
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
  have hgm2 : GhostR n L (RefineCore.midSt s₀ split1 (cellEnd st₀.ptn L.level split1)) m2 :=
    hgm.toR.unch hu12 d.ba_bS d.bc_bS (Ne.symm d.bS_bB) d.bW_bS
  -- the splitter's word window
  dsimp only
  refine wp_windowThenG hwsp2 hw2 (by omega) ht2.m
    (worksetOf_words_ne (Nat.le_of_lt h12) (hlabs split1 (by omega)) hr2) ?_
  intro lo w hwin hw0 hz hlo0 hhi0 le2' hlo hwn gw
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
  have hm4 := hm2.unchAt hok hA hu4
  have hgm4 := hgm2.unch hu4 (hA 5 (by decide)) hcR hBR hWR
  have hS4 := hw2.unch hu4 nSR
  refine wp_cellsCallC hr3 hA hok hm4 hi hnc hsym h12 h2n hr2 hwin hw0 hz
    ((hcv.unch hu12 d.bc_bS).unch hu4 hcR) ((hwv.unch hu12 d.bW_bS).unch hu4 hWR)
    ((hbv.unch hu12 hBS).unch hu4 hBR) hS4 hc4 hf4 hpa4 hL
    ((hpv.unch hu12 hBS).unch hu4 hBR) hPo hcap ?_
  intro m' _ hcert hm' hi' hcl' hu hkA hag hW' hBk'
  obtain ⟨aw', hm'⟩ := hm'
  obtain ⟨s', hs', hi'', hg', -, -, -⟩ := ghost_nontrivial (by rw [oC_zero]; decide) hok hA hm4 h12 h2n hnc hsym
    hc4 hf4 hgm4 him hS4 hr2 hwin hw0 hz hlo0 hhi0 hcert hag.1
  obtain ⟨F', hF', hl'⟩ := RefineCore.loop_fuel_next G hi0 hIS.nc hIS.pick hF0 (hstep.trans hs')
  rw [hrs] at hF'
  have hagE : Hybrid.Footprint.Agrees mE (rcLocs n L bR) m' :=
    (((hIS.x.ag.trans (hIS.agrees.1.widen rcLocs_act)).trans hagA2.1).trans
      (hg4.widen (rcLocs_single (by rw [oC_zero]; decide) (by rw [oC_zero]; decide)))).trans
      (hag.1.widen rcLocs_cells)
  have hout4 : ∀ z : Z, intOfZ z < 88 →
      ¬ Hybrid.Footprint.InWritten [⟨bR, oC Ptrofs.zero, 112, true, false⟩] bR z := by
    rintro z hz ⟨l, hl, -, -, h1, -⟩
    rw [List.mem_singleton] at hl
    subst hl
    dsimp only at h1
    rw [oC_zero] at h1; omega
  refine hQ _ m' ⟨aw', hm', ?_, ?_, hi'⟩
    ⟨⟨hcl', hBk', hW',
      (((hx.sT.unch hu12 (Ne.symm nSR)).agrees hg4).keep (hkA.keep bR)),
      hc4.keep (hkA.keep bR),
      hpa4.agreesB hag,
      (((hx.fields.unch hu12 (Ne.symm nSR)).agrees hg4 hout4).agrees hag.1 (cellsLocs_outR hA))⟩,
      hagE, (PlainAt.unch hu4 nSR _ _ (hIS.x.ws.agreesB hIS.agrees |>.agreesB hagA2)).agreesB hag,
      s', F', hg', hi'', hF', hl0.trans hl'⟩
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

/-- `refine_core`'s main loop on the ghost: from memory holding the model state `s₀`, it
leaves memory holding the model's loop result `s'` (`RefineCore.loop` with fuel `4n + 8`),
which holds HexGraphIso's `refineLoop`, and writes only inside `refine_core`'s regions
since `mE`. -/
theorem wp_mainLoopCG {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} {Q : Post} {le : temp_env}
    {m mE : mem} {st₀ : RefineSt n} {s₀ : RefineCore.St} (hok : Ok n L) (hA : L.Apart bR)
    (hcS : L.M ≤ L.capS) (hsym : GSymm ctx) (hd : DoneK (KR bR) le m L ctx st₀)
    (hx : XC n L bR m st₀) (hg : Ghost n L s₀ st₀ m) (hi : RefineCore.Inv (parOf n L) L.level s₀ st₀)
    (hag : Hybrid.Footprint.Agrees mE (rcLocs n L bR) m)
    (hws : PlainAt m L.bS (Ptrofs.unsigned Ptrofs.zero) (8 * L.M))
    (hQ : ∀ le' m' s', DoneK (KR bR) le' m' L ctx (refineLoop ctx L.level (4 * n + 8) st₀) →
      XC n L bR m' (refineLoop ctx L.level (4 * n + 8) st₀) →
      Ghost n L s' (refineLoop ctx L.level (4 * n + 8) st₀) m' →
      RefineCore.Inv (parOf n L) L.level s' (refineLoop ctx L.level (4 * n + 8) st₀) →
      RefineCore.loop (parOf n L) (4 * n + 8) s₀ = some s' →
      Hybrid.Footprint.Agrees mE (rcLocs n L bR) m' →
      PlainAt m' L.bS (Ptrofs.unsigned Ptrofs.zero) (8 * L.M) →
      Unch m m' (L.writesAt bR) → Alloc.KeepA m m' → Q.normal E0 empty_env le' m') :
    Wp xi ge dense.fn.refine_core mainLoopC Q empty_env le m := by
  rw [mainLoopC_eq]
  refine wp_mainLoopKE D0_sem D0_delP (by decide) True.intro hok
    (kR_stab _ (by decide)) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (wp_trivialCG hok hA)
    (wp_nontrivialCG hok hA hcS hsym) hd ⟨hx, hag, hws, s₀, 4 * n + 8, hg, hi, refineFuel_lt_init st₀, rfl⟩ ?_
  intro le' m' hd' hX hstop hu hk
  obtain ⟨hx', hag', hws', s, F, hg', hi', hF, hl⟩ := hX
  obtain ⟨aw, hm, -⟩ := id hd'
  refine hQ le' m' s hd' hx' hg' hi' ?_ hag' hws' hu hk
  rw [hl]
  exact RefineCore.loop_stopped (glob_of hok hm) hi' hstop (by omega)

end NautyVerified.Proofs.Refine
