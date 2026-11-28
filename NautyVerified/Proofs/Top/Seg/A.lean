import NautyVerified.Proofs.Top.Seg.Tac

/-!
# Segment A: `nauty()` from its entry to `tInit`

`segA`: the dispatch copy (`wp_headG`), the size checks, `tMain`, the nine
allocations, the target-cell reset, the option copies and the partition, from
`TopCtx` to `BndB`.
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

variable {ge : genv} [E : NautyEnv ge] [T : TopEnv ge] {O : Ops} {n : Nat}
variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]
variable {xi : ExternalCalls}

theorem TopBlocks0.of {I : TopIn ge O n} {m₀ mE m1 : mem} {bI : block}
    (_ : TopCtx I m₀ mE m1 bI) (pw : (topNew0 I bI).Pairwise (· ≠ ·))
    (fresh : ∀ x ∈ topNew0 I bI, ¬ Mem.valid_block m₀ x) : TopBlocks0 I m₀ bI := ⟨pw, fresh⟩

theorem TopCtx.blocks {I : TopIn ge O n} {m₀ mE m1 : mem} {bI : block} {cb : Nat → Nat × block}
    (_ : TopCtx I m₀ mE m1 bI) (pw : (topNew I bI cb).Pairwise (· ≠ ·))
    (fresh : ∀ x ∈ topNew I bI cb, ¬ Mem.valid_block m₀ x)
    (cbFresh : ∀ i < 9, ¬ Mem.valid_block m1 (cb i).2)
    (caps : ∀ i (h : i < (allocDsG I.a.M n).length), (allocDsG I.a.M n)[i].n ≤ (cb i).1) :
    TopBlocks I m₀ m1 bI cb := ⟨pw, fresh, cbFresh, caps⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem segA (I : TopIn ge O n) : SegA xi I := by
  rcases I with ⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst, bc,
    capD, bD⟩, C, L, Lw, Em⟩
  intro hH Q m₀ mE m1 bI hC hk
  have hC' := hC
  obtain ⟨hI, hu0, hgrow0, hfresh, hbD0, hbDn, hWk, hnW, hTab, hDW, hcapD, hZD, hopt, hgr, hgok,
    hlab, hptn, ⟨ov, hob⟩, hcpre, hbcp, hstR, hpw, hn0, hnmax, hM0, hnM, hMl, hbI, hfI, hu1, hg1⟩ :=
    hC'
  have hL := hH.laws
  have hsort := hH.sort
  have hlt := hH.lt
  have hlast := hH.last
  dsimp only at *
  show Wp xi ge dense.fn.nauty Nauty.body Q (nEnv bI)
    (nTempsG bg bl bp bo bopt bst bD bc (2 * 500 * M) M n) m1
  -- sizes
  have hn6 : n < 1073741824 := by omega
  have hMl' : M < 33554432 := by omega
  let nT := nTempsG bg bl bp bo bopt bst bD bc (2 * 500 * M) M n
  let pars : List ident := [dense.id.g_arg, dense.id.lab, dense.id.ptn, dense.id.active_arg,
    dense.id.orbits_arg, dense.id.options, dense.id.stats_arg, dense.id.ws_arg, dense.id.worksize,
    dense.id.m_arg, dense.id.n_arg, dense.id.canong_arg]
  have hmA : PTree.get dense.id.m_arg nT = some (.Vint (ir M)) := by
    simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss]
  have hnA : PTree.get dense.id.n_arg nT = some (.Vint (ir n)) := by
    simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss]
  -- the caller's blocks, `initstatus` and the external blocks
  have hgB : ∀ z ∈ D.graphBlocks gl bg, ¬ Mem.valid_block m₀ z ∧ Mem.valid_block mE z :=
    fun z hz => hfresh z (List.mem_append_left _ hz)
  have hbg := D.graphBlocks_head gl bg
  have hNew : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], ¬ Mem.valid_block m₀ x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hgB _ hbg).1
    · exact (hfresh _ (by simp)).1
    · exact (hfresh _ (by simp)).1
    · exact (hfresh _ (by simp)).1
    · exact (hfresh _ (by simp)).1
    · exact (hfresh _ (by simp)).1
    · exact hbD0
    · exact fun h => hbI (hgrow0 _ h)
  have hcD : 0 < capD := by omega
  have hvD : Mem.valid_block mE bD :=
    Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((hDW.mal hcD).perm 0 (by decide) (by omega))
  have hvA1 : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], Mem.valid_block m1 x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg1 _ (hgB _ hbg).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ hvD
    · exact Alloc.valid_of_access hfI
  have hP : [bg, bl, bp, bo, bst, bc, bD, bI].Pairwise (· ≠ ·) := by
    have h1 : [bg, bl, bp, bo, bst, bc].Pairwise (· ≠ ·) := by
      rw [List.pairwise_append] at hpw
      refine List.Pairwise.cons (fun b hb => hpw.2.2 bg hbg b hb) hpw.2.1
    have hbI' : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD], x ≠ bI := by
      intro x hx he; subst he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h | h | h | h | h | h | h <;> rw [h] at hbI
      · exact hbI (hgB _ hbg).2
      all_goals first | exact hbI hvD | exact hbI (hfresh _ (by simp)).2
    have hbD' : ∀ x ∈ [bg, bl, bp, bo, bst, bc], x ≠ bD := by
      intro x hx he; subst he
      apply hbDn
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h | h | h | h | h | h <;> rw [h]
      · exact List.mem_append_left _ hbg
      all_goals simp
    have hl : [bg, bl, bp, bo, bst, bc, bD, bI] = [bg, bl, bp, bo, bst, bc] ++ [bD, bI] := rfl
    rw [hl, List.pairwise_append]
    refine ⟨h1, List.Pairwise.cons (by simpa using hbI' bD (by simp)) (List.pairwise_singleton _ _), ?_⟩
    intro x hx y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl
    · exact hbD' x hx
    · refine hbI' x ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with h | h | h | h | h | h <;> simp [h]
  have hB0 := TopBlocks0.of hC hP hNew
  have hAE : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], ∀ z ∈ E.blocks, x ≠ z :=
    fun x hx z hz => ne_of_valid (hNew x hx) (hI.envValid z hz)
  have hX := hI.ext
  have hXE : ∀ x ∈ [bopt, bout, bua, bdg], ∀ z ∈ E.blocks, x ≠ z :=
    fun x hx z hz he => (hI.extEnv x hx).1 (he ▸ hz)
  have hAX : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], ∀ y ∈ [bopt, bout, bua, bdg], x ≠ y :=
    fun x hx y hy => ne_of_valid (hNew x hx) (hI.extValid y hy)
  have hEw : ∀ z ∈ E.blocks, z ≠ D.wsP ∧ z ≠ D.wsS ∧ z ∉ D.globs := fun z hz =>
    ⟨fun he => D.globs_env _ D.wsP_mem (he ▸ hz), fun he => D.globs_env _ D.wsS_mem (he ▸ hz),
      fun hg => D.globs_env _ hg hz⟩
  have hXw : ∀ x ∈ [bopt, bout, bua, bdg], x ≠ D.wsP ∧ x ≠ D.wsS ∧ x ∉ D.globs := fun x hx =>
    ⟨fun he => (hI.extEnv x hx).2 (he ▸ D.wsP_mem), fun he => (hI.extEnv x hx).2 (he ▸ D.wsS_mem),
      (hI.extEnv x hx).2⟩
  have hAg : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], x ∉ D.globs :=
    fun x hx hg => hNew x hx (hI.globsValid x hg)
  have hGA : ∀ z ∈ D.graphBlocks gl bg, ∀ b ∈ [bl, bp, bo, bst, bc], z ≠ b :=
    fun z hz b hb => (List.pairwise_append.1 hpw).2.2 z hz b hb
  have hRE : ∀ b ∈ fnsG D.toDispatchRep bout bua, ∀ z ∈ E.blocks, b ≠ z :=
    fun b hb z hz he => (hI.fns b hb).env (he ▸ hz)
  have hRA : ∀ b ∈ fnsG D.toDispatchRep bout bua, ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], b ≠ x :=
    fun b hb x hx he => hNew x hx (he ▸ Mem.perm_valid_block _ _ _ _ _ (hI.fns b hb).perm)
  -- the frame from the initial memory to the entry
  have U01 : Unch m₀ m1 (fun z => ¬ Mem.valid_block m₀ z ∨ z ∈ [bopt, D.wsP, D.wsS]) :=
    (hu0.trans (hu1.mono fun z hz => .inr (.inr (.inr fun h => hz (hgrow0 _ h))))).mono
      fun z hz => by
        rcases hz with h | h | h | h
        · exact .inr (by simp [h])
        · exact .inr (by simp [h])
        · exact .inr (by simp [h])
        · exact .inl h
  have hvO1 : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m1 z := fun z h => hg1 _ (hgrow0 _ h)
  have hfn : ∀ b ∈ fnsG D.toDispatchRep bout bua, Mem.perm m1 b (zOfInt 0) .Cur .Nonempty := by
    intro b hb
    refine (Keep.unch U01 ?_).perm _ _ (hI.fns b hb).perm
    have := hI.fns b hb
    simp only [_root_.not_or, List.mem_cons, List.mem_nil_iff, or_false, Classical.not_not]
    exact ⟨Mem.perm_valid_block _ _ _ _ _ this.perm, this.opt, this.wsP, this.wsS⟩
  -- head: the dispatch copy
  have hdgr : Mem.range_perm m1 bdg (zOfInt 0) (zOfInt 88) .Cur .Readable :=
    rperm_unch U01 (by tgn) hI.dvecR
  have hoE : OptionsAtG m1 bopt bout bua bdg :=
    hopt.unch hu1 (fun h => h (hgrow0 _ (hI.extValid _ (by simp))))
  refine wp_headG D.toDispatchRep (M := M)
    (by simp (config := {decide := true}) only [nTempsG, temps_gso, temps_gss])
    hoE (hXE _ (by simp) _ (by simp [NautyEnv.blocks]))
    (fun i hi => by rw [U01.load _ _ _ (by tgn)]; exact hI.dvec i hi)
    ((Mem.valid_pointer_nonempty_perm _ _ _).2 (Mem.perm_implies _ _ _ _ _ _
      (hdgr (zOfInt 0) ⟨by change intOfZ _ ≤ intOfZ _; exact Int.le_refl _,
        by change intOfZ _ < intOfZ _; decide⟩) (.perm_any_N _)))
    (Ne.symm (hXE _ (by simp) _ (by simp [NautyEnv.blocks])))
    (rperm_unch U01 (by tgn) hI.nauty.dispatch)
    (fun b hb => by
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact hfn _ (by simp [fnsG]))
    (by simp (config := {decide := true}) only [nTempsG, temps_gso, temps_gss])
    (by omega) ?_
  intro le2 m2 hD2 hu2 hg2 hle2
  have hL2 : ∀ x ∈ pars, PTree.get x le2 = PTree.get x nT := fun x hx =>
    hle2 x (by rintro rfl; revert hx; (try dsimp only); decide) (by rintro rfl; revert hx; (try dsimp only); decide)
      (by rintro rfl; revert hx; (try dsimp only); decide) (by rintro rfl; revert hx; (try dsimp only); decide)
  -- sizes
  refine wp_tSizes (M := M) (n := n)
    (by rw [hL2 _ (by decide)]; exact hmA) (by rw [hL2 _ (by decide)]; exact hnA)
    hn0 (by omega) hnM (by omega) ?_
  intro le3 hle3
  have hL3 : ∀ x ∈ pars, PTree.get x le3 = PTree.get x nT := fun x hx => by
    rw [hle3 x (by rintro rfl; revert hx; (try dsimp only); decide), hL2 x hx]
  -- the frames: `A` from the initial memory, `B` from the entry
  have B1 : Unch m1 m1 (fun z => ¬ Mem.valid_block m1 z ∨ z ∈ ([] : List block)) := Unch.refl _ _
  have A2 := fam (G' := [E.dispatch]) U01 hu2 (fun z h => .inr (by simp [h]))
  have B2 := fam (G' := [E.dispatch]) B1 hu2 (fun z h => .inr (by simp [h]))
  -- main: `m`, `n` and the checks
  refine wp_tMainG D (M := M) (n := n)
    (by rw [hle3 _ (by decide), hL2 _ (by decide)]; exact hmA)
    (by rw [hle3 _ (by decide), hL2 _ (by decide)]; exact hnA) (by omega) (by omega)
    ((hI.nauty.ints0 E.m (by simp [ints0G])).writable |> A2.access _ _ _ _ (by tgn))
    ((hI.nauty.ints0 E.n (by simp [ints0G])).writable |> A2.access _ _ _ _ (by tgn)) hD2
    ((Keep.unch hu2 (by tgn)).perm _ _ (hfn _ (by simp [fnsG]))) (by tgn) (by tgn) ?_
  intro m3 hMm3 hNn3 hu3 hg3
  have A3 := fam (G' := [E.m, E.n]) A2 hu3 (fun z h => .inr (by rcases h with rfl | rfl <;> simp))
  have B3 := fam (G' := [E.m, E.n]) B2 hu3 (fun z h => .inr (by rcases h with rfl | rfl <;> simp))
  have hv13 : ∀ z, Mem.valid_block m1 z → Mem.valid_block m3 z := fun z h => hg3 _ (hg2 _ h)
  -- the nine allocations
  have hag : Alloc.DynD.globals (allocDsG M n) = [E.nautyDefltworkSz, E.nautyDefltwork, E.nautyFixedptsSz,
      E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz, E.nautyWorkperm,
      E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab, E.nautyFirstcodeSz,
      E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz, E.nautyFirsttc] := rfl
  refine wp_tAllocG (M := M) (n := n) hMm3 hNn3 hM0 hn0 hn6 hMl' ?_ ?_
  · intro d hd b
    simp only [allocDsG, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hI.nauty.nautyDefltwork _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyFixedpts _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyActive _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyWorkperm _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyFirstlab _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyCanonlab _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyFirstcode _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyCanoncode _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyFirsttc _ b).keep A3 (by tgn) (by tgn) (fun h => absurd h (Nat.lt_irrefl 0))
  intro le4 m4 cb hcb hdist hu4 hg4 hle4
  rw [hag] at hu4
  have A4 := fam (G' := [E.nautyDefltworkSz, E.nautyDefltwork, E.nautyFixedptsSz,
      E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz, E.nautyWorkperm,
      E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab, E.nautyFirstcodeSz,
      E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz, E.nautyFirsttc])
    A3 hu4 (fun z h => h.elim .inr fun h => .inl fun hv => h (hv13 _ (hvO1 _ hv)))
  have B4 := fam (G' := [E.nautyDefltworkSz, E.nautyDefltwork, E.nautyFixedptsSz,
      E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz, E.nautyWorkperm,
      E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab, E.nautyFirstcodeSz,
      E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz, E.nautyFirsttc])
    B3 hu4 (fun z h => h.elim .inr fun h => .inl fun hv => h (hv13 _ hv))
  have F3 : Unch m3 m4 (fun z => ¬ Mem.valid_block m1 z ∨ z ∈ [E.nautyDefltworkSz, E.nautyDefltwork,
      E.nautyFixedptsSz, E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz,
      E.nautyWorkperm, E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab,
      E.nautyFirstcodeSz, E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz,
      E.nautyFirsttc]) := hu4.mono fun z h => h.elim .inr fun h => .inl fun hv => h (hv13 _ hv)
  obtain ⟨d0, c0', f0, z0⟩ := hcb 0 (by simp [allocDsG])
  obtain ⟨d1, c1, f1, z1⟩ := hcb 1 (by simp [allocDsG])
  obtain ⟨d2, c2, f2, z2⟩ := hcb 2 (by simp [allocDsG])
  obtain ⟨d3, c3, f3, z3⟩ := hcb 3 (by simp [allocDsG])
  obtain ⟨d4, c4, f4, z4⟩ := hcb 4 (by simp [allocDsG])
  obtain ⟨d5, c5, f5, z5⟩ := hcb 5 (by simp [allocDsG])
  obtain ⟨d6, c6, f6, z6⟩ := hcb 6 (by simp [allocDsG])
  obtain ⟨d7, c7, f7, z7⟩ := hcb 7 (by simp [allocDsG])
  obtain ⟨d8, c8, f8, z8⟩ := hcb 8 (by simp [allocDsG])
  simp only [allocDsG, List.getElem_cons_zero, List.getElem_cons_succ] at d0 c0' z0 d1 c1 z1 d2 c2 z2 d3 c3 z3 d4 c4 z4 d5 c5 z5 d6 c6 z6 d7 c7 z7 d8 c8 z8
  have hfA : ∀ i < 9, ¬ Mem.valid_block m3 (cb i).2 := fun i hi =>
    (hcb i (by simpa [allocDsG] using hi)).2.2.1
  have p0 : 0 < (cb 0).1 := by omega
  have p1 : 0 < (cb 1).1 := by omega
  have p2 : 0 < (cb 2).1 := by omega
  have p3 : 0 < (cb 3).1 := by omega
  have p4 : 0 < (cb 4).1 := by omega
  have p5 : 0 < (cb 5).1 := by omega
  have p6 : 0 < (cb 6).1 := by omega
  have p7 : 0 < (cb 7).1 := by omega
  have p8 : 0 < (cb 8).1 := by omega
  have hvC : ∀ x ∈ [(cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2,
      (cb 7).2, (cb 8).2], Mem.valid_block m4 x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d0.mal p0).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d1.mal p1).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d2.mal p2).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d3.mal p3).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d4.mal p4).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d5.mal p5).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d6.mal p6).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d7.mal p7).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d8.mal p8).perm 0 (by decide) (by omega))
  -- the caller's and the allocated blocks
  have hv14 : ∀ z, Mem.valid_block m1 z → Mem.valid_block m4 z := fun z h => hg4 _ (hv13 _ h)
  have hvO4 : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m4 z := fun z h => hv14 _ (hvO1 _ h)
  have hLl : [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2,
      (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2] = [bg, bl, bp, bo, bst, bc, bD, bI] ++
      [(cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2] := rfl
  have hC3 : ∀ x ∈ [(cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2,
      (cb 7).2, (cb 8).2], ¬ Mem.valid_block m3 x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact f0 | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8
  have hNew' := hNew
  have hNew : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], ¬ Mem.valid_block m₀ x := by
    intro x hx
    rw [hLl, List.mem_append] at hx
    rcases hx with h | h
    · exact hNew' x h
    · exact fun hv => hC3 x h (hv13 _ (hvO1 _ hv))
  have hvA4 : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], Mem.valid_block m4 x := by
    intro x hx
    rw [hLl, List.mem_append] at hx
    rcases hx with h | h
    · exact hv14 _ (hvA1 x h)
    · exact hvC x h
  have hP' := hP
  have hP : [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2,
      (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2].Pairwise (· ≠ ·) := by
    rw [hLl, List.pairwise_append]
    refine ⟨hP', ?_, ?_⟩
    · have : [(cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2,
          (cb 8).2] = (List.range 9).map fun i => (cb i).2 := rfl
      rw [this, List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_
      exact hdist i j hij (by simpa [allocDsG] using List.mem_range.1 hj)
    · intro x hx y hy he
      exact hC3 y hy (he ▸ hv13 _ (hvA1 x hx))
  have hAE : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], ∀ z ∈ E.blocks, x ≠ z :=
    fun x hx z hz => ne_of_valid (hNew x hx) (hI.envValid z hz)
  have hAX : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], ∀ y ∈ [bopt, bout, bua, bdg], x ≠ y :=
    fun x hx y hy => ne_of_valid (hNew x hx) (hI.extValid y hy)
  have hAg : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], x ∉ D.globs :=
    fun x hx hg => hNew x hx (hI.globsValid x hg)
  have hRA : ∀ b ∈ fnsG D.toDispatchRep bout bua, ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI,
      (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2],
      b ≠ x :=
    fun b hb x hx he => hNew x hx (he ▸ Mem.perm_valid_block _ _ _ _ _ (hI.fns b hb).perm)
  have hB := hC.blocks hP hNew (fun i hi h => hfA i hi (hv13 _ h)) (fun i h => (hcb i h).2.1)
  have hvc0 : Mem.valid_block m4 (cb 0).2 := hvC _ (by simp)
  have hvc1 : Mem.valid_block m4 (cb 1).2 := hvC _ (by simp)
  have hvc2 : Mem.valid_block m4 (cb 2).2 := hvC _ (by simp)
  have hvc3 : Mem.valid_block m4 (cb 3).2 := hvC _ (by simp)
  have hvc4 : Mem.valid_block m4 (cb 4).2 := hvC _ (by simp)
  have hvc5 : Mem.valid_block m4 (cb 5).2 := hvC _ (by simp)
  have hvc6 : Mem.valid_block m4 (cb 6).2 := hvC _ (by simp)
  have hvc7 : Mem.valid_block m4 (cb 7).2 := hvC _ (by simp)
  have hvc8 : Mem.valid_block m4 (cb 8).2 := hvC _ (by simp)
  -- the target-cell list
  have hL4 : ∀ x ∈ pars, PTree.get x le4 = PTree.get x nT := fun x hx => by
    rw [hle4 x (by
      intro d hd
      simp only [allocDsG, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by rintro rfl; revert hx; (try dsimp only); decide, by rintro rfl; revert hx; (try dsimp only); decide⟩), hL3 x hx]
  have F2 : Unch m2 m4 (fun z => ¬ Mem.valid_block m1 z ∨ z ∈ [E.m, E.n] ++ [E.nautyDefltworkSz,
      E.nautyDefltwork, E.nautyFixedptsSz, E.nautyFixedpts, E.nautyActiveSz, E.nautyActive,
      E.nautyWorkpermSz, E.nautyWorkperm, E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz,
      E.nautyCanonlab, E.nautyFirstcodeSz, E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode,
      E.nautyFirsttcSz, E.nautyFirsttc]) :=
    fam (hu3.mono fun z h => .inr (by rcases h with rfl | rfl <;> simp)) F3 (fun z h => h)
  refine wp_tTc (M := M) (hMm3.unch F3 (by tgn)) hM0 (by omega)
    (hI.nauty.allocM.unch A4 (by tgn)) (hI.nauty.tcnode0.unch A4 (by tgn)) ?_
  intro le5 m5 hA5 hT5 hu5 hg5 hle5
  have hp5 : ∀ z, (z = E.allocM ∨ z = E.tcnode0) → False ∨ z ∈ [E.allocM, E.tcnode0] :=
    fun z h => .inr (by rcases h with rfl | rfl <;> simp)
  have A5 := fam A4 hu5 (fun z h => (hp5 z h).elim False.elim .inr)
  have B5 := fam B4 hu5 (fun z h => (hp5 z h).elim False.elim .inr)
  have F2 := fam F2 hu5 (fun z h => (hp5 z h).elim False.elim .inr)
  have F3 := fam F3 hu5 (fun z h => (hp5 z h).elim False.elim .inr)
  have F4 : Unch m4 m5 (fun z => ¬ Mem.valid_block m4 z ∨ z ∈ [E.allocM, E.tcnode0]) :=
    hu5.mono fun z h => (hp5 z h).elim False.elim .inr
  have hL5 : ∀ x ∈ pars, PTree.get x le5 = PTree.get x nT := fun x hx => by
    rw [hle5 x (by rintro rfl; revert hx; (try dsimp only); decide), hL4 x hx]
  -- the option copies
  have hW6 : ∀ x ∈ optTargetsG, Mem.valid_access m5 x.1 x.2 (zOfInt 0) .Writable := by
    intro x hx
    simp only [optTargetsG, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h
    all_goals first
      | (refine A5.access _ _ _ _ (by tgn) (hI.nauty.ints0 _ ?_).writable; simp [ints0G]; done)
      | (refine A5.access _ _ _ _ (by tgn) (hI.nauty.ptrs0 _ ?_).writable; simp [ptrs0G]; done)
  refine wp_tOptsG (bo := bo) (bst := bst) (bc := bc)
    (by rw [hL5 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL5 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL5 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL5 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (hoE.unch B5 (by tgn))
    (by
      intro x hx
      simp only [optTargetsG, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> tgn)
    hW6 ((Keep.unch B5 (by tgn)).perm _ _ (hfn bout (by simp [fnsG])))
    ((Keep.unch B5 (by tgn)).perm _ _ ((Keep.unch hu1 (fun h => h (hfresh bc (by simp)).2)).perm _ _
      hbcp)) ?_
  intro le6 m6 hF6 hu6 hg6 hle6
  have A6 := fam (G' := optTargetsG.map Prod.snd) A5 hu6 (fun z h => .inr h)
  have B6 := fam (G' := optTargetsG.map Prod.snd) B5 hu6 (fun z h => .inr h)
  have F2 := fam (G' := optTargetsG.map Prod.snd) F2 hu6 (fun z h => .inr h)
  have F3 := fam (G' := optTargetsG.map Prod.snd) F3 hu6 (fun z h => .inr h)
  have F4 := fam (G' := optTargetsG.map Prod.snd) F4 hu6 (fun z h => .inr h)
  have F5 : Unch m5 m6 (fun z => ¬ Mem.valid_block m4 z ∨ z ∈ optTargetsG.map Prod.snd) :=
    hu6.mono fun z h => .inr h
  have hL6 : ∀ x ∈ pars, PTree.get x le6 = PTree.get x nT := fun x hx => by
    rw [hle6 x (by rintro rfl; revert hx; (try dsimp only); decide) (by rintro rfl; revert hx; (try dsimp only); decide)
      (by rintro rfl; revert hx; (try dsimp only); decide), hL5 x hx]
  -- `ptn` and `active`
  have hA6 : Mem.load .Mint64 m6 E.nautyActive (zOfInt 0) = some (.Vptr (cb 2).2 Ptrofs.zero) := by
    rw [F4.load _ _ _ (by tgn)]; exact d2.ptr p2
  have haw6 := (arr_of_dyn d2 z2 p2 .Mint64 rfl rfl _ rfl _ c2).unch F4 (by tgn)
  refine wp_tPtnG (ends := ends) hsort hlt hlast hn0 hn6 hnM hM0 hMl'
    (by rw [hL6 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (hoE.unch B6 (by tgn))
    (by rw [hL6 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL6 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    ((hptn.unch hu1 (fun h => h (hfresh bp (by simp)).2)).unch B6 (by tgn))
    (hNn3.unch F3 (by tgn)) (hMm3.unch F3 (by tgn)) hA6 haw6
    (hI.nauty.tables.nautyBit.unch A6 (by tgn))
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨by tgn, by tgn⟩)
    (by tgn) ?_
  intro le7 m7 harr7 hnc7 hact7 hk7 hu7 hg7 hle7
  have hp7 : ∀ z, (z = bp ∨ z = (cb 2).2) → False ∨ z ∈ [bp, (cb 2).2] :=
    fun z h => .inr (by rcases h with rfl | rfl <;> simp)
  have A7 := fam A6 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have B7 := fam B6 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F2 := fam F2 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F3 := fam F3 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F4 := fam F4 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F5 := fam F5 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F6 : Unch m6 m7 (fun z => ¬ Mem.valid_block m4 z ∨ z ∈ [bp, (cb 2).2]) :=
    hu7.mono fun z h => (hp7 z h).elim False.elim .inr
  have hL7 : ∀ x ∈ pars, PTree.get x le7 = PTree.get x nT := fun x hx => by
    rw [hle7 x (by rintro rfl; revert hx; (try dsimp only); decide) (by rintro rfl; revert hx; (try dsimp only); decide)
      (by rintro rfl; revert hx; (try dsimp only); decide) (by rintro rfl; revert hx; (try dsimp only); decide), hL6 x hx]
  have hv47 : ∀ z, Mem.valid_block m4 z → Mem.valid_block m7 z := fun z h => hg7 _ (hg6 _ (hg5 _ h))
  -- the procedures' state up to `init`
  have hW1 : D.Work m1 ∧ ∀ z, D.IsWork m1 z → D.IsWork mE z :=
    D.work_unch hWk hu1 (fun z hz h => h (D.globs_valid hWk z (D.wglobs_sub z hz)))
      (fun z hz => absurd hz (hnW z)) hg1
  have hTab1 : D.Tables m1 := D.tables_unch hTab hu1 (fun z hz _ h => h (D.globs_valid hWk z hz))
  have hW7 := D.work_unch hW1.1 B7 (fun z hz => by have hzg := D.wglobs_sub z hz; tgn)
    (fun z hz => absurd (hW1.2 z hz) (hnW z)) (fun z h => hv47 _ (hv14 _ h))
  have hnW7 : ∀ z, ¬ D.IsWork m7 z := fun z h => hnW z (hW1.2 z (hW7.2 z h))
  have hTab7 := D.tables_unch hTab1 B7 (fun z hzg _ => by tgn)
  have hET7 : Dispatch.ETables m7 := hI.nauty.tables.unch A7 (by tgn) (by tgn) (by tgn)
  have hGR7 : D.GraphRep m7 gl bg Ptrofs.zero G M :=
    D.graph_unch (D.graph_unch hgr hu1 (fun z hz h => h (hgB z hz).2)) B7
      (fun z hzG => by have hz0 := (hC.fresh z (List.mem_append_left _ hzG)).1; tgn)
  have hCP7 : D.CanonPre m7 bc Ptrofs.zero M n :=
    hL.pre_unch (hL.pre_unch hcpre hu1 (fun h => h (hfresh bc (by simp)).2)) B7 (by tgn)
  have hfr7 : Unch m1 m7 (fun z => ¬ Mem.valid_block m1 z ∨ z ∈ writesA
      (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst, bc, capD, bD⟩,
        C, L, Lw, Em⟩ : TopIn ge O n)) := by
    refine B7.mono fun z hz => ?_
    rcases hz with h | h
    · exact .inl h
    · have h' : z ∈ writesA (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp,
          bo, bst, bc, capD, bD⟩, C, L, Lw, Em⟩ : TopIn ge O n) ++ [(cb 2).2] := by
        simpa only [writesA, List.append_assoc, List.nil_append, List.cons_append,
          List.singleton_append] using h
      rcases List.mem_append.1 h' with h | h
      · exact .inr h
      · exact .inl (by rw [List.mem_singleton.1 h]; exact fun hv => hfA 2 (by decide) (hv13 _ hv))
  refine hk cb le7 m7
    { ctx := hC
      blocks := hB
      temps := hL7
      numcells := hnc7
      frame := hfr7
      grow := fun z h => hv47 _ (hv14 _ h)
      cbValid := fun i hi => hv47 _ (hvC _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩ :
        (cb i).2 ∈ (List.range 9).map fun i => (cb i).2))
      disp := fun i hi => (hD2 i hi).unch F2 (by tgn)
      mm := hMm3.unch F3 (by tgn)
      nn := hNn3.unch F3 (by tgn)
      opts := by
        intro x hx
        simp only [optFactsG, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
          exact (hF6 _ (by simp [optFactsG])).unch F6 (by tgn)
      options := hoE.unch B7 (by tgn)
      dyn := by
        intro i h
        match i, h with
        | 0, _ => exact d0.keep F4 (by tgn) (by tgn) (fun _ => Keep.unch F4 (by tgn))
        | 1, _ => exact d1.keep F4 (by tgn) (by tgn) (fun _ => Keep.unch F4 (by tgn))
        | 2, _ => exact d2.keep F4 (by tgn) (by tgn) (fun _ =>
            ((Keep.unch hu5 (by tgn)).trans (Keep.unch hu6 (by tgn))).trans hk7)
        | 3, _ => exact d3.keep F4 (by tgn) (by tgn) (fun _ => Keep.unch F4 (by tgn))
        | 4, _ => exact d4.keep F4 (by tgn) (by tgn) (fun _ => Keep.unch F4 (by tgn))
        | 5, _ => exact d5.keep F4 (by tgn) (by tgn) (fun _ => Keep.unch F4 (by tgn))
        | 6, _ => exact d6.keep F4 (by tgn) (by tgn) (fun _ => Keep.unch F4 (by tgn))
        | 7, _ => exact d7.keep F4 (by tgn) (by tgn) (fun _ => Keep.unch F4 (by tgn))
        | 8, _ => exact d8.keep F4 (by tgn) (by tgn) (fun _ => Keep.unch F4 (by tgn))
      zeros := by
        intro i h h2
        match i, h with
        | 0, _ => exact z0.unch F4 (by tgn)
        | 1, _ => exact z1.unch F4 (by tgn)
        | 2, _ => exact absurd rfl h2
        | 3, _ => exact z3.unch F4 (by tgn)
        | 4, _ => exact z4.unch F4 (by tgn)
        | 5, _ => exact z5.unch F4 (by tgn)
        | 6, _ => exact z6.unch F4 (by tgn)
        | 7, _ => exact z7.unch F4 (by tgn)
        | 8, _ => exact z8.unch F4 (by tgn)
      ptn := harr7
      active := hact7
      allocM := hA5.unch F5 (by tgn)
      tcnode0 := hT5.unch F5 (by tgn)
      work := hW7.1
      noWork := hnW7
      tables := hTab7
      etables := hET7
      graph := hGR7
      cpre := hCP7 }

end Generic

end NautyVerified.Proofs.Top
