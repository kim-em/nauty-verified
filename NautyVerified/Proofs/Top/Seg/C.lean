import NautyVerified.Proofs.Top.Seg.Tac
import NautyVerified.Proofs.Top.NautyRoot

/-!
# Segment C: the root search state and the root call

`segC`: from `BndC`, the root state `SearchAtG … (rootG lab0 ends c0) true false`
(`BndC.rootAt`), then `firstpathnode0`'s call at level 1 with the empty
`tcnode` chain (`wp_tRootG`), ending in `BndD`.

The search's blocks `S.blocksG` are distinct: the caller's, the workspace's,
the allocations' and `userautomproc`'s blocks, the shared globals and `D`'s
globals are (`TopBlocks`, `TopInitG`, `envSearch_pw`), and the store's blocks
are `canong`'s block or new since `init` (`BndC.canonNew`), so apart from the
others (`pw_insert`).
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

namespace Seg

/-- Replacing the entry `c` of a distinct list by the distinct list `C` whose
entries are `c` or not valid in `m`, when the other entries are valid in `m`. -/
theorem pw_insert {L₁ L₂ C : List block} {c : block} {m : mem}
    (h : (L₁ ++ c :: L₂).Pairwise (· ≠ ·)) (hC : C.Pairwise (· ≠ ·))
    (hv : ∀ z, z ∈ L₁ ∨ z ∈ L₂ → Mem.valid_block m z)
    (hc : ∀ z ∈ C, z = c ∨ ¬ Mem.valid_block m z) : (L₁ ++ C ++ L₂).Pairwise (· ≠ ·) := by
  have h1 := List.pairwise_append.1 h
  have h2 := List.pairwise_cons.1 h1.2.1
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨h1.1, hC, fun a ha b hb => ?_⟩, h2.2, fun a ha b hb => ?_⟩
  · rcases hc b hb with rfl | hb'
    · exact h1.2.2 a ha _ List.mem_cons_self
    · exact fun e => hb' (e ▸ hv a (.inl ha))
  · rcases List.mem_append.1 ha with ha | ha
    · exact h1.2.2 a ha b (List.mem_cons_of_mem _ hb)
    · rcases hc a ha with rfl | ha'
      · exact h2.1 b hb
      · exact fun e => ha' (e ▸ hv b (.inr hb))

/-- Four distinct lists, pairwise apart. -/
theorem pw4 {A N X Y : List block} (hA : A.Pairwise (· ≠ ·)) (hN : N.Pairwise (· ≠ ·))
    (hX : X.Pairwise (· ≠ ·)) (hY : Y.Pairwise (· ≠ ·))
    (hAN : ∀ a ∈ A, ∀ b ∈ N, a ≠ b) (hAX : ∀ a ∈ A, ∀ b ∈ X, a ≠ b)
    (hAY : ∀ a ∈ A, ∀ b ∈ Y, a ≠ b) (hNX : ∀ a ∈ N, ∀ b ∈ X, a ≠ b)
    (hNY : ∀ a ∈ N, ∀ b ∈ Y, a ≠ b) (hXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b) :
    (A ++ N ++ X ++ Y).Pairwise (· ≠ ·) := by
  simp only [List.pairwise_append, List.mem_append]
  refine ⟨⟨⟨hA, hN, hAN⟩, hX, fun a ha b hb => ?_⟩, hY, fun a ha b hb => ?_⟩
  · rcases ha with ha | ha
    · exact hAX a ha b hb
    · exact hNX a ha b hb
  · rcases ha with (ha | ha) | ha
    · exact hAY a ha b hb
    · exact hNY a ha b hb
    · exact hXY a ha b hb

end Seg

section Generic

variable {ge : genv} [E : NautyEnv ge] {O : Ops} {n : Nat}

/-- The shared globals among the search's blocks and the other blocks of `E`
are `E.blocks`. -/
theorem envSearch_perm : ((envSearch : List block) ++
    [E.nextelement, E.malloc, E.free, E.zalloc, E.permset, E.nautyDefltwork, E.nautyDefltworkSz,
     E.cartesian, E.linelength, E.outfile, E.invapplics, E.invsuccesses, E.invarsuclevel,
     E.firstpathnodeFn, E.othernodeFn, E.firstterminalFn, E.processnodeFn, E.recoverFn,
     E.nautyFn, E.maketargetcellFn, E.breakoutFn, E.fmpermFn, E.fmptnFn, E.orbjoinFn,
     E.shortpruneFn, E.longpruneFn, E.dorefFn, E.nautilCheck, E.nautilFreedyn,
     E.nautyFreedyn]).Perm E.blocks := by
  perm_lit

theorem envSearch_pw : (envSearch : List block).Pairwise (· ≠ ·) :=
  ((envSearch_perm.pairwise_iff (fun h => Ne.symm h)).2 E.distinct).sublist
    (List.sublist_append_left _ _)

theorem mem_blocks_of_envSearch {z : block} (h : z ∈ (envSearch : List block)) : z ∈ E.blocks :=
  envSearch_perm.subset (List.mem_append_left _ h)

variable [T : TopEnv ge] [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]
variable {xi : ExternalCalls}

omit T in
/-- `topS`'s offsets are 0. -/
theorem topS_sb0 (I : TopIn ge O n) (cb : Nat → Nat × block) : (topS I cb).sb = 0 := rfl

omit T in
theorem topS_sb (I : TopIn ge O n) (cb : Nat → Nat × block) (k : Int) : (topS I cb).sb + k = k := by
  rw [topS_sb0, Int.zero_add]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The root search state, from `BndC`. -/
theorem BndC.rootAt (I : TopIn ge O n) (hH : TopHyps xi I) {m₀ mE m1 : mem} {bI : block}
    {cb : Nat → Nat × block} {le7 : temp_env} {m7 : mem} {cl : I.D.CLoc} {leR : temp_env}
    {mR : mem} (hc : BndC I m₀ mE m1 bI cb le7 m7 cl leR mR) :
    SearchAtG I.D.toDispatchRep mR (topS I cb) I.a.gl cl I.a.G I.root true false := by
  rcases I with ⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst, bc,
    capD, bD⟩, C, L, Lw, Em⟩
  have hb := hc.prev
  have hC := hb.ctx
  have hB := hb.blocks
  have hC' := hC
  obtain ⟨hI, hu0, hgrow0, hfresh, hbD0, hbDn, hWk, hnW, hTab, hDW, hcapD, hZD, hopt, hgr, hgok,
    hlab, hptn, -, hcpre, hbcp, hstR, hpw, hn0, hnmax, hM0, hnM, hMl, hbI, hfI, hu1, hg1⟩ := hC'
  have fA := hb.frame
  have gA := hb.grow
  have fB := hc.frame
  have gB := hc.grow
  dsimp only at *
  have hwP : D.wsP ∈ D.globs := D.wsP_mem
  have hwS : D.wsS ∈ D.globs := D.wsS_mem
  have hwPn : D.wsP ∉ D.wglobs := D.wsP_nw
  have hwSn : D.wsS ∉ D.wglobs := D.wsS_nw
  have hcD : 0 < capD := by omega
  have hvD : Mem.valid_block mE bD :=
    Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((hDW.mal hcD).perm 0 (by decide) (by omega))
  have v0 := hb.cbValid 0 (by decide)
  have v1 := hb.cbValid 1 (by decide)
  have v2 := hb.cbValid 2 (by decide)
  have v3 := hb.cbValid 3 (by decide)
  have v4 := hb.cbValid 4 (by decide)
  have v5 := hb.cbValid 5 (by decide)
  have v6 := hb.cbValid 6 (by decide)
  have v7 := hb.cbValid 7 (by decide)
  have v8 := hb.cbValid 8 (by decide)
  -- the frame from the initial memory
  have U0R := Unch.trans_or (Unch.trans_or (Unch.trans_or hu0 hu1) fA) fB
  -- the pointer globals, option copies and dispatch vector
  have hd : ∀ (i : Nat) (hi : i < 11), FieldAt mR .Mint64 E.dispatch (8 * (i : Int))
      ((dispatchOfG D.toDispatchRep M)[i]'(by rw [dispatchOfG_length]; exact hi)) :=
    fun i hi => (hb.disp i hi).unch fB (by tgn)
  have hF := fun {c : memory_chunk} {b : block} {v : val}
      (h : (c, b, v) ∈ optFactsG bout bua bo bst) => (hb.opts.get h).unch fB
  -- the allocations
  have hblank : O.rows c0 = O.blank G := hH.blank
  have d2 : DynAt m7 E.nautyActive E.nautyActiveSz 8 (cb 2).1 (cb 2).2 := hb.dyn 2 (by simp [allocDsG])
  have d3 : DynAt m7 E.nautyWorkperm E.nautyWorkpermSz 4 (cb 3).1 (cb 3).2 := hb.dyn 3 (by simp [allocDsG])
  have d4 : DynAt m7 E.nautyFirstlab E.nautyFirstlabSz 4 (cb 4).1 (cb 4).2 := hb.dyn 4 (by simp [allocDsG])
  have d5 : DynAt m7 E.nautyCanonlab E.nautyCanonlabSz 4 (cb 5).1 (cb 5).2 := hb.dyn 5 (by simp [allocDsG])
  have d6 : DynAt m7 E.nautyFirstcode E.nautyFirstcodeSz 2 (cb 6).1 (cb 6).2 := hb.dyn 6 (by simp [allocDsG])
  have d7 : DynAt m7 E.nautyCanoncode E.nautyCanoncodeSz 2 (cb 7).1 (cb 7).2 := hb.dyn 7 (by simp [allocDsG])
  have d8 : DynAt m7 E.nautyFirsttc E.nautyFirsttcSz 4 (cb 8).1 (cb 8).2 := hb.dyn 8 (by simp [allocDsG])
  have z3 : Zeros m7 (cb 3).2 (4 * (cb 3).1) := hb.zeros 3 (by simp [allocDsG]) (by decide)
  have z4 : Zeros m7 (cb 4).2 (4 * (cb 4).1) := hb.zeros 4 (by simp [allocDsG]) (by decide)
  have z5 : Zeros m7 (cb 5).2 (4 * (cb 5).1) := hb.zeros 5 (by simp [allocDsG]) (by decide)
  have z6 : Zeros m7 (cb 6).2 (2 * (cb 6).1) := hb.zeros 6 (by simp [allocDsG]) (by decide)
  have z7 : Zeros m7 (cb 7).2 (2 * (cb 7).1) := hb.zeros 7 (by simp [allocDsG]) (by decide)
  have z8 : Zeros m7 (cb 8).2 (4 * (cb 8).1) := hb.zeros 8 (by simp [allocDsG]) (by decide)
  have c1 : M ≤ (cb 1).1 := hB.caps 1 (by simp [allocDsG])
  have c2 : M ≤ (cb 2).1 := hB.caps 2 (by simp [allocDsG])
  have c3 : n ≤ (cb 3).1 := hB.caps 3 (by simp [allocDsG])
  have c4 : n ≤ (cb 4).1 := hB.caps 4 (by simp [allocDsG])
  have c5 : n ≤ (cb 5).1 := hB.caps 5 (by simp [allocDsG])
  have c6 : n + 2 ≤ (cb 6).1 := hB.caps 6 (by simp [allocDsG])
  have c7 : n + 2 ≤ (cb 7).1 := hB.caps 7 (by simp [allocDsG])
  have c8 : n + 2 ≤ (cb 8).1 := hB.caps 8 (by simp [allocDsG])
  have c3p : 0 < (cb 3).1 := by omega
  have c4p : 0 < (cb 4).1 := by omega
  have c5p : 0 < (cb 5).1 := by omega
  have c6p : 0 < (cb 6).1 := by omega
  have c7p : 0 < (cb 7).1 := by omega
  have c8p : 0 < (cb 8).1 := by omega
  have hrep : ∀ {k : Nat} {i : Nat}, i < k → (Array.replicate k (0 : Nat))[i]! = 0 := fun hi => by
    rw [getElem!_pos _ _ (by simpa using hi)]; simp
  have hrepZ : ∀ {k : Nat} {i : Nat}, i < k → (Array.replicate k (0 : Int))[i]! = 0 := fun hi => by
    rw [getElem!_pos _ _ (by simpa using hi)]; simp
  have hgW : ∀ z ∈ D.graphBlocks gl bg, z ∉ D.wglobs := fun z hz hw =>
    (hfresh z (List.mem_append_left _ hz)).1 (hI.globsValid z (D.wglobs_sub _ hw))
  have hNW := fun x hx hw => hB.fresh x hx (hI.globsValid x (D.wglobs_sub _ hw))
  have nw_bl : bl ∉ D.wglobs := hNW bl (by simp [topNew])
  have nw_bp : bp ∉ D.wglobs := hNW bp (by simp [topNew])
  have nw_bo : bo ∉ D.wglobs := hNW bo (by simp [topNew])
  have nw_bst : bst ∉ D.wglobs := hNW bst (by simp [topNew])
  have nw_bD : bD ∉ D.wglobs := hNW bD (by simp [topNew])
  have nw_1 : (cb 1).2 ∉ D.wglobs := hNW _ (by simp [topNew])
  have nw_2 : (cb 2).2 ∉ D.wglobs := hNW _ (by simp [topNew])
  have nw_3 : (cb 3).2 ∉ D.wglobs := hNW _ (by simp [topNew])
  have nw_4 : (cb 4).2 ∉ D.wglobs := hNW _ (by simp [topNew])
  have nw_5 : (cb 5).2 ∉ D.wglobs := hNW _ (by simp [topNew])
  have nw_6 : (cb 6).2 ∉ D.wglobs := hNW _ (by simp [topNew])
  have nw_7 : (cb 7).2 ∉ D.wglobs := hNW _ (by simp [topNew])
  have nw_8 : (cb 8).2 ∉ D.wglobs := hNW _ (by simp [topNew])
  have nw_ua : bua ∉ D.wglobs := fun h => (hI.extEnv bua (by simp)).2 (D.wglobs_sub _ h)
  -- the search's blocks
  have hL := hH.laws
  have hv7 : ∀ z, z ∈ D.graphBlocks gl bg ++ [bl, bp, bo, bst] ∨
      z ∈ [bD, (cb 2).2, (cb 1).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2, bua] ++ envSearch ++ D.globs → Mem.valid_block m7 z := by
    intro z hz
    rcases hz with h | h
    · rcases List.mem_append.1 h with h | h
      · exact gA _ (hg1 _ (hfresh z (List.mem_append_left _ h)).2)
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with h | h | h | h <;> rw [h] <;> top_valid
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
          rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> top_valid
        · exact gA _ (hg1 _ (hgrow0 _ (hI.envValid _ (mem_blocks_of_envSearch h))))
      · exact gA _ (hg1 _ (hgrow0 _ (hI.globsValid _ h)))
  have hCpw : (D.canonBlocks cl bc).Pairwise (· ≠ ·) := by
    by_cases hn : D.init = Vnullptr
    · rw [hL.null_blocks hn]; exact List.pairwise_singleton _ _
    · exact (hc.canonPw hn).1
  have hCnew : ∀ z ∈ D.canonBlocks cl bc, z = bc ∨ ¬ Mem.valid_block m7 z := by
    by_cases hn : D.init = Vnullptr
    · rw [hL.null_blocks hn]; exact fun z hz => .inl (List.mem_singleton.1 hz)
    · exact hc.canonNew hn
  have hbG : (topS ⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst,
      bc, capD, bD⟩, C, L, Lw, Em⟩ cb).blocksG D.toDispatchRep gl cl =
      (D.graphBlocks gl bg ++ [bl, bp, bo, bst]) ++ D.canonBlocks cl bc ++
        ([bD, (cb 2).2, (cb 1).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2, bua] ++ envSearch ++ D.globs) := by
    simp only [SLoc.blocksG, List.append_assoc]; rfl
  refine ⟨?fixed, ?scalars, ?stats, ?arrays, ?dyns, ?work, ?tables, ?distinct, hH.inv, hgok, hn0,
    show n < 1073741823 by omega, hnM, hM0, show M < 33554432 by omega⟩
  case fixed =>
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ :=
      (⟨hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide),
        hd 4 (by decide), hd 5 (by decide), hd 6 (by decide), hd 7 (by decide),
        hd 8 (by decide), hd 9 (by decide), hd 10 (by decide)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    simp only [dispatchOfG, dispatchSrcG, List.set_cons_succ, List.set_cons_zero,
      List.getElem_cons_zero, List.getElem_cons_succ] at d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
    exact
    { g := hc.g
      canong := hc.canong
      orbits := hF (by simp [optFactsG, topS]) (by tgn)
      stats := hF (by simp [optFactsG, topS]) (by tgn)
      workspace := hc.workspace
      worktop := hc.worktop
      mm := hb.mm.unch fB (by tgn)
      nn := hb.nn.unch fB (by tgn)
      getcanon := hF (by simp [optFactsG, topS]) (by tgn)
      digraph := hF (by simp [optFactsG, topS]) (by tgn)
      writeautoms := hF (by simp [optFactsG, topS]) (by tgn)
      domarkers := hF (by simp [optFactsG, topS]) (by tgn)
      doschreier := hF (by simp [optFactsG, topS]) (by tgn)
      tcLevel := hF (by simp [optFactsG, topS]) (by tgn)
      invarproc := hF (by simp [optFactsG, topS]) (by tgn)
      usernodeproc := hF (by simp [optFactsG, topS]) (by tgn)
      userlevelproc := hF (by simp [optFactsG, topS]) (by tgn)
      usercanonproc := hF (by simp [optFactsG, topS]) (by tgn)
      userautomproc := hF (by simp [optFactsG, topS]) (by tgn)
      dIsautom := d0
      dTestcanlab := d1
      dUpdatecan := d2
      dRefine := d3
      dRefine1 := d4
      dCheapautom := d5
      dTargetcell := d6
      kill := U0R.access _ _ _ _ (by tgn) hI.nauty.kill
      allocM := hb.allocM.unch fB (by tgn)
      mininv := ⟨ir 0, hF (v := .Vint (ir 0)) (by simp [optFactsG, topS]) (by tgn)⟩
      maxinv := ⟨ir 1, hF (v := .Vint (ir 1)) (by simp [optFactsG, topS]) (by tgn)⟩
      invarg := ⟨ir 0, hF (v := .Vint (ir 0)) (by simp [optFactsG, topS]) (by tgn)⟩
      dFreedyn := d7
      dCleanup := d10
      pis := hI.nauty.pis.unch U0R (by tgn) }
  -- the statics of the search and the statistics
  case scalars => exact
    { gcaFirst := (hI.nauty.ints0 E.gcaFirst (by simp [ints0G])).unch U0R (by tgn)
      gcaCanon := (hI.nauty.ints0 E.gcaCanon (by simp [ints0G])).unch U0R (by tgn)
      noncheaplevel := hc.noncheaplevel
      allsamelevel := (hI.nauty.ints0 E.allsamelevel (by simp [ints0G])).unch U0R (by tgn)
      eqlevFirst := (hI.nauty.ints0 E.eqlevFirst (by simp [ints0G])).unch U0R (by tgn)
      eqlevCanon := hc.eqlevCanon
      compCanon := (hI.nauty.ints0 E.compCanon (by simp [ints0G])).unch U0R (by tgn)
      samerows := (hI.nauty.ints0 E.samerows (by simp [ints0G])).unch U0R (by tgn)
      canonlevel := (hI.nauty.ints0 E.canonlevel (by simp [ints0G])).unch U0R (by tgn)
      stabvertex := (hI.nauty.ints0 E.stabvertex (by simp [ints0G])).unch U0R (by tgn)
      cosetindex := (hI.nauty.ints0 E.cosetindex (by simp [ints0G])).unch U0R (by tgn)
      needshortprune := hc.needshortprune }
  case stats => exact
    { numorbits := by rw [topS_sb]; exact hc.numorbits
      numgenerators := by rw [topS_sb]; exact hc.numgenerators
      numnodes := by rw [topS_sb]; exact hc.numnodes
      numbadleaves := by rw [topS_sb]; exact hc.numbadleaves
      maxlevel := fun h => absurd h (by decide)
      maxlevelW := by rw [topS_sb]; exact hc.maxlevelW
      tctotal := by rw [topS_sb]; exact hc.tctotal
      canupdates := by rw [topS_sb]; exact hc.canupdates
      fits := by rw [topS_sb]; decide
      perm := by rw [topS_sb, topS_sb0]; exact hc.stPerm
      errstatus := by rw [topS_sb]; exact hc.errstatus
      grpsize1 := ⟨_, by rw [topS_sb0]; exact hc.grpsize1⟩
      grpsize2 := ⟨_, by rw [topS_sb]; exact hc.grpsize2⟩ }
  -- the arrays
  case arrays => exact
    { lab := ((hlab.unch hu1 (by tgn)).unch fA (by tgn)).unch fB (by tgn)
      ptn := hb.ptn.unch fB (by tgn)
      orbits := hc.orbits
      active := let ⟨aw, ha, hr⟩ := hb.active; ⟨aw, ha.unch fB (by tgn), hr⟩
      fixedpts := ⟨fun _ => lr 0, hc.fixedpts, Set.setRep_zero hnM⟩
      workperm := ⟨_, (arr_of_dyn d3 z3 c3p .Mint32 rfl rfl _ rfl n c3).unch fB (by tgn)⟩
      firstlab := ((arr_of_dyn d4 z4 c4p .Mint32 rfl rfl _ rfl n c4).unch fB (by tgn)).congr
        fun i hi => by simp only [ints, rootG, SearchInf.initialC, initial]; rw [hrep hi]; rfl
      canonlab := ((arr_of_dyn d5 z5 c5p .Mint32 rfl rfl _ rfl n c5).unch fB (by tgn)).congr
        fun i hi => by simp only [ints, rootG, SearchInf.initialC, initial]; rw [hrep hi]; rfl
      firstcode := ((arr_of_dyn d6 z6 c6p .Mint16signed rfl rfl _ decode_short0 (n + 2) c6).unch fB
        (by tgn)).congr fun i hi => by
          simp only [shorts, rootG, SearchInf.initialC, initial]; rw [hrep hi]; rfl
      canoncode := ((arr_of_dyn d7 z7 c7p .Mint16signed rfl rfl _ decode_short0 (n + 2) c7).unch fB
        (by tgn)).congr fun i hi => by
          simp only [shorts, rootG, SearchInf.initialC, initial]; rw [hrep hi]; rfl
      firsttc := ((arr_of_dyn d8 z8 c8p .Mint32 rfl rfl _ rfl (n + 2) c8).unch fB (by tgn)).congr
        fun i hi => by simp only [intsZ, rootG, SearchInf.initialC]; rw [hrepZ hi]; rfl
      canong := by
        show D.CanonRep mR cl bc Ptrofs.zero M (O.rows c0) 0
        rw [hblank]; exact hc.canon
      autos := ⟨by simp [rootG, SearchInf.initialC, initial], ⟨fun _ => lr 0,
        (((arr_of_dyn hDW hZD hcD .Mint64 rfl rfl _ rfl _ hcapD).unch hu1 (by tgn)).unch fA
          (by tgn)).unch fB (by tgn),
        fun i hi => absurd hi (by simp [rootG, SearchInf.initialC, initial])⟩, hc.fmptr⟩
      graph := D.graph_unch hb.graph fB (fun z hz => by
        have := hgW z hz; have := (hfresh z (List.mem_append_left _ hz)).1; tgn) }
  -- the allocations' pairs and the workspace
  case dyns => exact
    { active := d2.keep fB (by tgn) (by tgn) (fun _ => Keep.unch fB (by tgn))
      fixedpts := hc.dynF
      workperm := d3.keep fB (by tgn) (by tgn) (fun _ => Keep.unch fB (by tgn))
      firstlab := d4.keep fB (by tgn) (by tgn) (fun _ => Keep.unch fB (by tgn))
      canonlab := d5.keep fB (by tgn) (by tgn) (fun _ => Keep.unch fB (by tgn))
      firstcode := d6.keep fB (by tgn) (by tgn) (fun _ => Keep.unch fB (by tgn))
      canoncode := d7.keep fB (by tgn) (by tgn) (fun _ => Keep.unch fB (by tgn))
      firsttc := d8.keep fB (by tgn) (by tgn) (fun _ => Keep.unch fB (by tgn))
      capA := c2
      capF := c1
      capWP := c3
      capFL := c4
      capCL := c5
      capFC := c6
      capCC := c7
      capTC := c8
      workspace := ((hDW.keep hu1 (by tgn) (by tgn) (fun _ => Keep.unch hu1 (by tgn))).keep fA
        (by tgn) (by tgn) (fun _ => Keep.unch fA (by tgn))).keep fB (by tgn) (by tgn)
        (fun _ => Keep.unch fB (by tgn))
      capWs := hcapD }
  case tables => exact ⟨hb.etables.unch fB (by tgn) (by tgn) (by tgn), hc.tables⟩
  case work =>
    refine ⟨hc.work, ⟨0, E.n, (hI.nauty.nautilWorkperm 4 E.n).keep U0R (by tgn) (by tgn)
      (fun h => absurd h (Nat.lt_irrefl 0)), fun h => absurd h (Nat.lt_irrefl 0),
      fun h => absurd h (Nat.lt_irrefl 0)⟩, ?_⟩
    intro z hz hm
    have h7 := hc.workNew z hz
    rw [hbG, List.mem_append, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact h7 (hv7 z (.inl hm))
    · by_cases hn : D.init = Vnullptr
      · rw [hL.null_blocks hn, List.mem_singleton] at hm
        exact h7 (hm ▸ gA _ (hg1 _ (hfresh bc (by simp)).2))
      · exact (hc.canonPw hn).2 z hm hz
    · exact h7 (hv7 z (.inr hm))
  case distinct =>
    rw [hbG]
    refine pw_insert (c := bc) (m := m7) ?_ hCpw hv7 hCnew
    have e : (D.graphBlocks gl bg ++ [bl, bp, bo, bst]) ++ bc :: ([bD, (cb 2).2, (cb 1).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2, bua] ++ envSearch ++ D.globs) =
        D.graphBlocks gl bg ++ [bl, bp, bo, bst, bc, bD, (cb 2).2, (cb 1).2, (cb 3).2, (cb 4).2,
          (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2, bua] ++ envSearch ++ D.globs := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e]
    have hNE : ∀ a ∈ [bl, bp, bo, bst, bc, bD, (cb 2).2, (cb 1).2, (cb 3).2, (cb 4).2,
        (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2, bua], a ∉ E.blocks ∧ a ∉ D.globs := by
      intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
        first
        | exact hI.extEnv bua (by simp)
        | exact ⟨fun h => hB.fresh _ (by simp [topNew]) (hI.envValid _ h),
            fun h => hB.fresh _ (by simp [topNew]) (hI.globsValid _ h)⟩
    refine pw4 (List.pairwise_append.1 hpw).1 ?_ envSearch_pw D.globs_distinct ?_
      (fun a ha b hb => ne_of_valid' (hfresh a (List.mem_append_left _ ha)).1
        (hI.envValid b (mem_blocks_of_envSearch hb)))
      (fun a ha b hb => ne_of_valid' (hfresh a (List.mem_append_left _ ha)).1 (hI.globsValid b hb))
      (fun a ha b hb e => (hNE a ha).1 (e ▸ mem_blocks_of_envSearch hb))
      (fun a ha b hb e => (hNE a ha).2 (e ▸ hb))
      (fun a ha b hb e => D.globs_env b hb (e ▸ mem_blocks_of_envSearch ha))
    · simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, imp_false, ne_eq, false_implies, implies_true]
      repeat' apply And.intro
      all_goals tgn
    · intro a ha b hb
      have := (hfresh a (List.mem_append_left _ ha)).1
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> tgn

set_option maxHeartbeats 1000000 in
theorem segC (I : TopIn ge O n) : SegC xi I := by
  intro hH Q m₀ mE m1 bI cb le7 m7 cl leR mR hc hk
  have hS := BndC.rootAt I hH hc
  have hC := hc.prev.ctx
  have hB := hc.prev.blocks
  have hU := hc.prev.frame
  have hUc := hc.frame
  have hg7 := hc.prev.grow
  have hgR := hc.grow
  have hU0 := Unch.trans_or (Unch.trans_or (Unch.trans_or hC.u0 hC.u1) hU) hUc
  have hlabT : PTree.get dense.id.«lab» leR = some (.Vptr (topS I cb).bl (topS I cb).lofs) := by
    rw [hc.temps _ (by decide)]
    simp (config := {decide := true}) only [TopArgs.temps, nTempsG, temps_gso, temps_gss]; rfl
  have hptnT : PTree.get dense.id.«ptn» leR = some (.Vptr (topS I cb).bp (topS I cb).pofs) := by
    rw [hc.temps _ (by decide)]
    simp (config := {decide := true}) only [TopArgs.temps, nTempsG, temps_gso, temps_gss]; rfl
  have hua : I.a.bua ∈ fnsG I.D.toDispatchRep I.a.bout I.a.bua := by simp [fnsG]
  have hRO := hC.init.fns _ hua
  have hnw : I.a.bua ∉ I.D.wglobs := fun h => (hC.init.extEnv I.a.bua (by simp)).2 (I.D.wglobs_sub _ h)
  refine wp_tRootG I.D I.C I.L I.Lw I.Em hH.off hH.first (S := topS I cb) (gl := I.a.gl) (cl := cl)
    (st := I.root) (nc := I.a.ends.length) hS
    ((hc.prev.tcnode0.unch hUc (by tgn) : FieldAt mR .Mint64 E.tcnode0 0 Vnullptr))
    ⟨by simp, fun p hp => absurd hp List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil⟩
    hH.aut hC.n0 hH.len hH.ok (by show Mem.valid_block mR I.a.bua; top_valid)
    ((Keep.unch hU0 (by tgn)).perm _ _ hRO.perm) hlabT hptnT hc.numcells ?_
  intro t m' r hS' hE' hch hF hW hun
  refine hk t _ m' ⟨hc, hS, hS', ?_, hch, hF, hW, hun, by simp only [temps_gss]; rfl, ?_⟩
  · rw [← hH.em]; exact hE'
  · intro x h1 h2
    rw [PTree.gso _ _ h1, PTree.gso _ _ h2]

end Generic

end NautyVerified.Proofs.Top
