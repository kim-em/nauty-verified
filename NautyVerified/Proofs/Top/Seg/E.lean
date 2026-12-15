import NautyVerified.Proofs.Top.Seg.Tac

/-!
# Segment E: `nauty()`'s release and its postcondition

`segE`: from `BndE`, the release stage (`wp_tFreeG`), then `topPost`: the
release of `initstatus` and `nautySpecG`'s postcondition, read off
`BndE.search` and `BndE.canon` through the release's frame.

The frames from the earlier bundles are joined into one frame from the root
call's memory `mR`: the search's blocks other than `userautomproc`'s, and the
blocks new since `init` (`m7`), the only ones a scratch block in use can be.
-/

namespace NautyVerified.Proofs.Top

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Alloc (DynAt Keep Zeros)
open NautyVerified.Proofs.Dispatch (Ops DispatchRep DispatchC)
open Hex.GraphIso.Nauty

open Seg

set_option linter.unusedSimpArgs false

section Generic

variable {ge : genv} [E : NautyEnv ge] {O : Ops} {n : Nat}

theorem envSearch_env : ∀ z ∈ (envSearch : List block), z ∈ E.blocks := by
  simp [envSearch, NautyEnv.blocks]

theorem freeGlobalsG_env : ∀ z ∈ (freeGlobalsG : List block), z ∈ E.blocks := by
  simp [freeGlobalsG, NautyEnv.blocks]

theorem defltwork_notin : E.nautyDefltwork ∉ (envSearch : List block) ∧
    E.nautyDefltworkSz ∉ (envSearch : List block) := by
  simp only [envSearch, List.mem_cons, List.mem_nil_iff, or_false, not_or]
  repeat' apply And.intro
  all_goals env_ne

/-- A block outside the parts of `S.blocksG` is outside it. -/
theorem notin_blocksG {D : DispatchRep ge O} {S : SLoc} {gl : D.GLoc} {cl : D.CLoc} {z : block}
    (hg : z ∉ D.graphBlocks gl S.bg) (h4 : z ∉ [S.bl, S.bp, S.bo, S.bst])
    (hc : z ∉ D.canonBlocks cl S.bc)
    (h10 : z ∉ [S.bws, S.bA, S.bF, S.bWP, S.bFL, S.bCL, S.bFC, S.bCC, S.bTC, S.bUA])
    (he : z ∉ (envSearch : List block)) (hgl : z ∉ D.globs) : z ∉ S.blocksG D gl cl := by
  intro h
  simp only [SLoc.blocksG, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h <;>
  first | exact hg h | exact h4 h | exact hc h | exact h10 h | exact he h | exact hgl h

/-- A block with a valid access is valid. -/
theorem valid_of_access {m : mem} {c : memory_chunk} {b : block} {o : Z}
    {p : Common.Memtype.permission} (h : Mem.valid_access m c b o p) : Mem.valid_block m b :=
  Mem.perm_valid_block _ _ o .Cur p (h.1 o ⟨by change intOfZ _ ≤ intOfZ _; exact Int.le_refl _, by
    change intOfZ _ < intOfZ _
    rw [intOfZ_add]
    have : intOfZ (Common.Memdata.size_chunk c) = csize c := rfl
    have := csize_pos c
    omega⟩)

variable [T : TopEnv ge]
variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]
variable {xi : ExternalCalls}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem segE (I : TopIn ge O n) : SegE xi I := by
  intro hH m₀ mE m1 bI cb le7 m7 cl leR mR t leP mP le m he
  have hd := he.prev
  have hc := hd.prev
  have hb := hc.prev
  have hC := hb.ctx
  have hB := hb.blocks
  have hs := he.search
  have g17 := hb.grow
  have g7R := hc.grow
  have gRP := hd.frame.2
  have gPm := he.step.1.2
  -- nautil.c's `workperm` pair is still at capacity 0 at the root call
  have hNR : DynAt mR E.nautilWorkperm E.nautilWorkpermSz 4 0 I.a.bg :=
    ((((hC.init.nauty.nautilWorkperm 4 I.a.bg).keep hC.u0 (by tgn) (by tgn)
      (fun h => absurd h (Nat.lt_irrefl 0))).keep hC.u1 (by tgn) (by tgn)
      (fun h => absurd h (Nat.lt_irrefl 0))).keep hb.frame (by tgn) (by tgn)
      (fun h => absurd h (Nat.lt_irrefl 0))).keep hc.frame (by tgn) (by tgn)
      (fun h => absurd h (Nat.lt_irrefl 0))
  -- every scratch block in use is new since `init`
  have wR : ∀ z, IsWorkG I.D.toDispatchRep mR z → ¬ Mem.valid_block m7 z := by
    rintro z (h | ⟨c, hc0, dz⟩)
    · exact hc.workNew z h
    · exact (dyn_zero_ne hNR dz hc0).elim
  have wP : ∀ z, IsWorkG I.D.toDispatchRep mP z → ¬ Mem.valid_block m7 z := fun z h =>
    (hd.workMono z h).elim (wR z) fun h' hv => h' (g7R _ hv)
  have wM : ∀ z, IsWorkG I.D.toDispatchRep m z → ¬ Mem.valid_block m7 z := fun z h =>
    (he.step.2 z h).elim (wP z) fun h' hv => h' (gRP _ (g7R _ hv))
  -- the frame from the root call to the release
  have uRm : Unch mR m (fun z => (z ∈ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl ∧ z ≠ I.a.bua) ∨
      ¬ Mem.valid_block m7 z) := by
    refine (Unch.trans_or hd.frame.1 he.step.1.1).mono fun z hz => ?_
    rcases hz with (⟨h, h', -⟩ | h | h | rfl | ⟨i, p, hp, -⟩ | ⟨i, p, hp, -⟩) | (⟨h, h', -⟩ | h | h)
    · exact .inl ⟨h, h'⟩
    · exact .inr fun hv => h (g7R _ hv)
    · exact .inr (wR z h)
    · exact .inl ⟨SLoc.mem_blocksG_of (D := I.D.toDispatchRep) (S := topS I cb) (gl := I.a.gl) (cl := cl) (.inr (.inr (.inr (.inr (.inl (by simp [envSearch])))))),
        by tgn⟩
    · simp at hp
    · simp at hp
    · exact .inl ⟨h, h'⟩
    · exact .inr fun hv => h (gRP _ (g7R _ hv))
    · exact .inr (wP z h)
  -- the store's blocks: `canong`'s, or new since `init`
  have hcan : ∀ z ∈ I.D.canonBlocks cl I.a.bc, z = I.a.bc ∨ ¬ Mem.valid_block m7 z := by
    intro z hz
    by_cases h0 : I.D.init = Vnullptr
    · rw [hH.laws.null_blocks h0] at hz; exact .inl (List.mem_singleton.1 hz)
    · exact hc.canonNew h0 z hz
  have nB : ∀ z, Mem.valid_block m7 z → z ≠ I.a.bc → z ∉ I.D.graphBlocks I.a.gl I.a.bg →
      z ∉ [I.a.bl, I.a.bp, I.a.bo, I.a.bst] → z ∉ [I.a.bD, (cb 2).2, (cb 1).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2,
        (cb 7).2, (cb 8).2] → z ≠ I.a.bua → z ∉ (envSearch : List block) → z ∉ I.D.globs →
      z ∉ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl := by
    intro z hv hne hg h4 h9 hua he hgl
    refine notin_blocksG hg h4 (fun h => (hcan z h).elim hne (· hv)) ?_ he hgl
    intro h
    simp only [topS, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;>
      first | exact hua h | (subst h; simp at h9)
  have outR : ∀ z, z ∉ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl → Mem.valid_block m7 z →
      ¬ ((z ∈ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl ∧ z ≠ I.a.bua) ∨ ¬ Mem.valid_block m7 z) :=
    fun z h hv h' => h'.elim (fun h'' => h h''.1) (· hv)
  have outRu : ∀ z, z = I.a.bua → Mem.valid_block m7 z →
      ¬ ((z ∈ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl ∧ z ≠ I.a.bua) ∨ ¬ Mem.valid_block m7 z) :=
    fun z h hv h' => h'.elim (fun h'' => h''.2 h) (· hv)
  -- `D`'s written globals, against the caller's and the new blocks
  have fNW : ∀ x ∈ topNew I bI cb, x ∉ I.D.wglobs := fun x hx => fresh_notin_wglobs hB.fresh hC hx
  have nw0 : (cb 0).2 ∉ I.D.wglobs := fNW _ (by simp [topNew])
  have nwI : bI ∉ I.D.wglobs := fNW _ (by simp [topNew])
  have nwl : I.a.bl ∉ I.D.wglobs := fNW _ (by simp [topNew])
  have nwo : I.a.bo ∉ I.D.wglobs := fNW _ (by simp [topNew])
  have nwst : I.a.bst ∉ I.D.wglobs := fNW _ (by simp [topNew])
  have nwc : I.a.bc ∉ I.D.wglobs := fNW _ (by simp [topNew])
  have nwO : I.a.bopt ∉ I.D.wglobs := fun h => TopCtx.ext_globs hC (by simp) (I.D.wglobs_sub _ h)
  have g07 : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m7 z := fun z h =>
    g17 _ (hC.g1 _ (hC.grow0 _ h))
  have gF : ∀ z, Mem.valid_block m₀ z → z ∉ I.D.graphBlocks I.a.gl I.a.bg := fun z hv h =>
    (hC.fresh _ (List.mem_append_left _ h)).1 hv
  have envOut : ∀ z, ¬ Mem.valid_block m₀ z → z ∉ (envSearch : List block) := fun z hz h =>
    hz (hC.init.envValid _ (envSearch_env _ h))
  -- the list
  obtain ⟨chain, hTcP, hToP, -, hnew⟩ := hd.chain
  have hflat : ∀ z ∈ chain.flatMap (fun p => [p.1, p.2]), ¬ Mem.valid_block mR z := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl
    · exact (hnew p hp).1
    · exact (hnew p hp).2
  have hvT : Mem.valid_block m7 E.tcnode0 := g07 _ (hC.init.envValid _ (by simp [NautyEnv.blocks]))
  have hTc : TcChain m I.a.M E.tcnode0 chain := by
    refine TcChain.unch he.step.1.1 hTcP fun z hz => ?_
    rcases List.mem_cons.1 hz with rfl | hz
    · rintro (h | h | h)
      · exact h.2.2 rfl
      · exact h (gRP _ (g7R _ hvT))
      · exact wP _ h hvT
    · obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨a1, a2, a3, a4⟩ := hToP.apart p hp
      obtain ⟨v1, v2⟩ := hToP.valid p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl
      · rintro (h | h | h)
        · exact a1 h.1
        · exact h v1
        · exact a3 h
      · rintro (h | h | h)
        · exact a2 h.1
        · exact h v2
        · exact a4 h
  have hTo := hToP.mono gPm he.step.2
  -- `defltwork`'s pair
  have hvDW : Mem.valid_block m7 E.nautyDefltwork :=
    g07 _ (hC.init.envValid _ (by simp [NautyEnv.blocks]))
  have hvDWS : Mem.valid_block m7 E.nautyDefltworkSz :=
    g07 _ (hC.init.envValid _ (by simp [NautyEnv.blocks]))
  have hv0 : Mem.valid_block m7 (cb 0).2 := hb.cbValid 0 (by decide)
  have dwO : E.nautyDefltwork ∉ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl :=
    nB _ hvDW (by tgn) (gF _ (hC.init.envValid _ (by simp [NautyEnv.blocks]))) (by tgn) (by tgn)
      (by tgn) defltwork_notin.1 (by tgn)
  have dwSO : E.nautyDefltworkSz ∉ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl :=
    nB _ hvDWS (by tgn) (gF _ (hC.init.envValid _ (by simp [NautyEnv.blocks]))) (by tgn) (by tgn)
      (by tgn) defltwork_notin.2 (by tgn)
  have cb0O : (cb 0).2 ∉ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl :=
    nB _ hv0 (by tgn) (fun h => TopCtx.graph_cb hC hB h (k := 0) (by decide) rfl) (by tgn) (by tgn)
      (by tgn) (envOut _ (hB.fresh _ (by simp))) (fresh_notin_globs hB.fresh hC (by simp [topNew]))
  have hDW7 : DynAt m7 E.nautyDefltwork E.nautyDefltworkSz 8 (cb 0).1 (cb 0).2 :=
    hb.dyn 0 (by simp [allocDsG])
  have hDW : DynAt m E.nautyDefltwork E.nautyDefltworkSz 8 (cb 0).1 (cb 0).2 :=
    (hDW7.keep hc.frame (by tgn) (by tgn) (fun _ => Keep.unch hc.frame (by tgn))).keep uRm
      (outR _ dwO hvDW) (outR _ dwSO hvDWS) (fun _ => Keep.unch uRm (outR _ cb0O hv0))
  -- `freedyn`'s permission
  have hRF := hC.init.fns I.D.freedyn (by simp [fnsG])
  have hvF0 : Mem.valid_block m₀ I.D.freedyn := Mem.perm_valid_block _ _ _ _ _ hRF.perm
  have hvF7 : Mem.valid_block m7 I.D.freedyn := g07 _ hvF0
  have hFw : I.D.freedyn ∉ I.D.wglobs := hRF.wglobs
  have hFR : ¬ ((I.D.freedyn ∈ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl ∧
      I.D.freedyn ≠ I.a.bua) ∨ ¬ Mem.valid_block m7 I.D.freedyn) := by
    by_cases hfu : I.D.freedyn = I.a.bua
    · exact outRu _ hfu hvF7
    · exact outR _ (nB _ hvF7 (by tgn) (gF _ hvF0) (by tgn) (by tgn) hfu
        (fun h => hRF.env (envSearch_env _ h)) hRF.globs) hvF7
  have hpF : Mem.perm m I.D.freedyn (zOfInt 0) .Cur .Nonempty := by
    have h1 := (Keep.unch hC.u0 (by tgn)).perm _ _ hRF.perm
    have h2 := (Keep.unch hC.u1 (by tgn)).perm _ _ h1
    have h3 := (Keep.unch hb.frame (by tgn)).perm _ _ h2
    have h4 := (Keep.unch hc.frame (by tgn)).perm _ _ h3
    exact (Keep.unch uRm hFR).perm _ _ h4
  refine wp_tFreeG I.D hs hTc hTo hDW hpF ⟨by tgn, by tgn⟩
    (fun z hz => ⟨fun h => wM z hz (h ▸ hvDW), fun h => wM z hz (h ▸ hvDWS),
      fun h => wM z hz (h ▸ hvF7)⟩)
    (fun _ => ⟨cb0O, fun h => wM _ h hv0, fun h => hflat _ h (g7R _ hv0), by tgn, by tgn⟩)
    (fun z hz => ⟨fun h => dwO (h ▸ hz), fun h => dwSO (h ▸ hz)⟩)
    (fun z hz => ⟨fun h => hflat z hz (h ▸ g7R _ hvDW), fun h => hflat z hz (h ▸ g7R _ hvDWS)⟩) ?_
  intro m' hu hg
  -- the release's frame
  have nF0 : ∀ z, Mem.valid_block m7 z → z ∉ (freeGlobalsG : List block) →
      z ∉ [(cb 2).2, (cb 1).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2, I.a.bD] →
      z ≠ (cb 0).2 → z ∉ I.D.wglobs → z ≠ I.D.wsP → z ≠ I.D.wsS →
      ¬ FreeSetG I.D.toDispatchRep m (topS I cb) chain (cb 0).1 (cb 0).2 z := by
    rintro z hv h1 h2 h3 h4 h5 h6 (h | h | ⟨-, h⟩ | h | h | h | h | h)
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact wM z h hv
    · exact hflat z h (g7R _ hv)
    · exact h4 h
    · exact h5 h
    · exact h6 h
  have hvDE : Mem.valid_block mE I.a.bD := by
    have := hC.capD; have := hC.M0
    exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable
      ((hC.dyn.mal (by omega)).perm 0 (by decide) (by omega))
  have hvD7 : Mem.valid_block m7 I.a.bD := by top_valid
  have nF1 : ∀ z, z ∈ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl → ¬ Mem.valid_block m7 z →
      ¬ FreeSetG I.D.toDispatchRep m (topS I cb) chain (cb 0).1 (cb 0).2 z := by
    rintro z hz hv (h | h | ⟨-, rfl⟩ | h | h | h | rfl | rfl)
    · exact hv (g07 _ (hC.init.envValid _ (freeGlobalsG_env _ h)))
    · simp only [topS, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hv hvD7 | exact hv (hb.cbValid _ (by decide))
    · exact hv hv0
    · exact hs.work_not h hz
    · obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact (hTo.apart p hp).1 hz
      · exact (hTo.apart p hp).2.1 hz
    · exact hv (g07 _ (hC.init.globsValid _ (I.D.wglobs_sub _ h)))
    · exact hv (g07 _ (hC.init.globsValid _ I.D.wsP_mem))
    · exact hv (g07 _ (hC.init.globsValid _ I.D.wsS_mem))
  have hvI7 : Mem.valid_block m7 bI := g17 _ (valid_of_access hC.bIfree)
  have kL : ∀ z ∈ [I.a.bl, I.a.bo, I.a.bst, I.a.bc],
      ¬ FreeSetG I.D.toDispatchRep m (topS I cb) chain (cb 0).1 (cb 0).2 z ∧ z ≠ bI := by
    intro z hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      exact ⟨nF0 _ (by top_valid) (by simp only [freeGlobalsG]; tgn) (by tgn) (by tgn) (by tgn)
        (by tgn) (by tgn), by tgn⟩
  have kG : ∀ z ∈ I.D.graphBlocks I.a.gl I.a.bg,
      ¬ FreeSetG I.D.toDispatchRep m (topS I cb) chain (cb 0).1 (cb 0).2 z ∧ z ≠ bI := by
    intro z hz
    have hf := hC.fresh z (List.mem_append_left _ hz)
    exact ⟨nF0 _ (g17 _ (hC.g1 _ hf.2)) (fun h => hf.1 (hC.init.envValid _ (freeGlobalsG_env _ h)))
      (by tgn) (by tgn) (fun h => hf.1 (hC.init.globsValid _ (I.D.wglobs_sub _ h)))
      (fun h => hf.1 (h ▸ hC.init.globsValid _ I.D.wsP_mem))
      (fun h => hf.1 (h ▸ hC.init.globsValid _ I.D.wsS_mem)), TopCtx.graph_bI hC hz⟩
  have kC : ∀ z ∈ I.D.canonBlocks cl I.a.bc,
      ¬ FreeSetG I.D.toDispatchRep m (topS I cb) chain (cb 0).1 (cb 0).2 z ∧ z ≠ bI := by
    intro z hz
    rcases hcan z hz with rfl | hnv
    · exact kL _ (by simp)
    · exact ⟨nF1 z (SLoc.mem_blocksG_of (D := I.D.toDispatchRep) (S := topS I cb) (gl := I.a.gl)
        (cl := cl) (.inr (.inr (.inl hz)))) hnv, fun h => hnv (h ▸ hvI7)⟩
  -- `initstatus` is released on return
  have bIO : bI ∉ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl :=
    nB _ hvI7 (by tgn) (fun h => TopCtx.graph_bI hC h rfl) (by tgn) (by tgn) (by tgn)
      (envOut _ (hB.fresh _ (by simp))) (fresh_notin_globs hB.fresh hC (by simp [topNew]))
  have hfI : Mem.valid_access m' .Mint32 bI (zOfInt 0) .Freeable :=
    hu.access _ _ _ _ (nF0 bI hvI7 (by simp only [freeGlobalsG]; tgn) (by tgn) (by tgn) (by tgn)
      (by tgn) (by tgn)) (uRm.access _ _ _ _ (outR _ bIO hvI7) hc.bIfree)
  obtain ⟨m'', hfree⟩ := Mem.range_perm_free _ _ _ _ hfI.1
  have hu15 : Unch m' m'' (· = bI) := Alloc.Unch.free hfree
  -- the options block
  have hvO7 : Mem.valid_block m7 I.a.bopt := g07 _ (hC.init.extValid _ (by simp))
  have boO : I.a.bopt ∉ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl :=
    nB _ hvO7 (by tgn) (gF _ (hC.init.extValid _ (by simp))) (by tgn) (by tgn) (by tgn)
      (fun h => TopCtx.ext_env hC (x := I.a.bopt) (by simp) (envSearch_env _ h) rfl)
      (hC.init.extEnv _ (by simp)).2
  have hkB := kL I.a.bst (by simp)
  refine ⟨m'', ?_, ?_⟩
  · show Mem.free_list m' [(bI, zOfInt 0, Cfrontend.Ctypes.sizeof ge.genv_cenv tint)] = some m''
    simp only [Mem.free_list]
    rw [show Cfrontend.Ctypes.sizeof ge.genv_cenv tint =
      ZArith.BinInt.Z.add (zOfInt 0) (Common.Memdata.size_chunk .Mint32) from rfl, hfree]
  dsimp only [TopIn.spec, nautySpecG]
  have hvP7 : Mem.valid_block m7 E.pis := g07 _ (hC.init.envValid _ (by simp [NautyEnv.blocks]))
  refine ⟨?_, ?_, ?_, ⟨cl, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show t ++ E0 = t from List.append_nil t]; exact hd.emits
  · exact (hs.arrays.lab.unch hu (kL I.a.bl (by simp)).1).unch hu15 (kL I.a.bl (by simp)).2
  · exact (hs.arrays.orbits.unch hu (kL I.a.bo (by simp)).1).unch hu15 (kL I.a.bo (by simp)).2
  · exact I.D.canon_unch (I.D.canon_unch he.canon hu fun z hz => (kC z hz).1) hu15
      fun z hz => (kC z hz).2
  · intro z hz
    rcases hcan z hz with rfl | hnv
    · tgn
    · exact fun h => hnv (h ▸ hvO7)
  · intro z hz
    rcases hcan z hz with rfl | hnv
    · tgn
    · exact fun h => hnv (h ▸ hvP7)
  · exact (hs.stats.numorbits.unch hu hkB.1).unch hu15 hkB.2
  · exact (hs.stats.numgenerators.unch hu hkB.1).unch hu15 hkB.2
  · exact (hs.stats.errstatus.unch hu hkB.1).unch hu15 hkB.2
  · exact (hs.stats.numnodes.unch hu hkB.1).unch hu15 hkB.2
  · exact (hs.stats.numbadleaves.unch hu hkB.1).unch hu15 hkB.2
  · exact ((hs.stats.maxlevel rfl).unch hu hkB.1).unch hu15 hkB.2
  · exact (hs.stats.tctotal.unch hu hkB.1).unch hu15 hkB.2
  · exact (hs.stats.canupdates.unch hu hkB.1).unch hu15 hkB.2
  · exact rperm_unch hu15 hkB.2 (rperm_unch hu hkB.1 hs.stats.perm)
  · intro z hz
    have h := hg _ (gPm _ (gRP _ (g7R _ (g17 _ (hC.g1 _ hz)))))
    unfold Mem.valid_block at h ⊢
    rw [Mem.nextblock_free _ _ _ _ _ hfree]; exact h
  · exact hu15.access _ _ _ _ (by tgn) (hu.access _ _ _ _
      (nF0 _ hvO7 (by simp only [freeGlobalsG]; tgn) (by tgn) (by tgn) (by tgn) (by tgn) (by tgn))
      (uRm.access _ _ _ _ (outR _ boO hvO7) (hc.frame.access _ _ _ _ (by tgn)
        hb.options.digraph.writable)))
  · exact I.D.graph_unch (I.D.graph_unch hs.arrays.graph hu fun z hz => (kG z hz).1) hu15
      fun z hz => (kG z hz).2
  · exact (hs.fixed.pis.unch hu (nF0 _ hvP7 (by simp only [freeGlobalsG]; tgn) (by tgn) (by tgn)
      (by tgn) (by tgn) (by tgn))).unch hu15 (by tgn)

end Generic

end NautyVerified.Proofs.Top
