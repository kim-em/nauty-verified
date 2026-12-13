import NautyVerified.Proofs.Top.Seg.Tac

/-!
# Segment B: `nauty()` from `tInit` to `tRoot`

`segB`: `g`, `canong`, `initstatus` and `dispatch.init` (`wp_tInitG`), the
orbits (`wp_tOrbits`), the statistics, `fixedpts` and the level counters
(`wp_tStats`), and the workspace globals (`wp_tWork`), from `BndB` to `BndC`.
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

omit T in
/-- A read-only block of the initial memory is outside the frame of `SegA`
from there. -/
theorem ReadOnlyG.notA {I : TopIn ge O n} {m₀ m1 : mem} {bI : block} {cb : Nat → Nat × block}
    {b : block} (hB : TopBlocks I m₀ m1 bI cb)
    (hR : ReadOnlyG I.D.toDispatchRep I.a.bopt m₀ b) :
    ¬ (¬ Mem.valid_block m₀ b ∨ b ∈ [I.a.bopt, I.D.wsP, I.D.wsS] ++ writesA I) := by
  have hv : Mem.valid_block m₀ b := Mem.perm_valid_block _ _ _ _ _ hR.perm
  have hbp : b ≠ I.a.bp := fun h => hB.fresh I.a.bp (by simp [topNew]) (h ▸ hv)
  have hE : ∀ z ∈ E.blocks, b ≠ z := fun z hz h => hR.env (h ▸ hz)
  simp only [_root_.not_or, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    Classical.not_not, writesA, optTargetsG, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_nil]
  refine ⟨hv, hR.opt, hR.wsP, hR.wsS, ?_⟩
  repeat' apply And.intro
  all_goals first | exact hbp | (refine hE _ ?_; top_mem)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem segB (I : TopIn ge O n) : SegB xi I := by
  rcases I with ⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst, bc,
    capD, bD⟩, C, L, Lw, Em⟩
  intro hH Q m₀ mE m1 bI cb le7 m7 hb hk
  have hC := hb.ctx
  have hB := hb.blocks
  have hI := hC.init
  have hL := hH.laws
  have hg17 := hb.grow
  have hg0 := hC.grow0
  have hg1 := hC.g1
  dsimp only at hC hB hI hL hg17 hg0 hg1
  have hn0 : 0 < n := hC.n0
  have hM0 : 0 < M := hC.M0
  have hnM : n ≤ 64 * M := hC.nM
  have hMl : M ≤ 1024 := hC.Ml
  have hnmax : n ≤ 65536 := hC.nmax
  have hn6 : n < 1073741824 := by omega
  have hMl' : M < 33554432 := by omega
  let nT := nTempsG bg bl bp bo bopt bst bD bc (2 * 500 * M) M n
  let pars : List ident := [dense.id.g_arg, dense.id.lab, dense.id.ptn, dense.id.active_arg,
    dense.id.orbits_arg, dense.id.options, dense.id.stats_arg, dense.id.ws_arg, dense.id.worksize,
    dense.id.m_arg, dense.id.n_arg, dense.id.canong_arg]
  have hL7 : ∀ x ∈ pars, PTree.get x le7 = PTree.get x nT := hb.temps
  have hvI1 : Mem.valid_block m1 bI := Alloc.valid_of_access hC.bIfree
  have hvc1 : Mem.valid_block m7 (cb 1).2 := hb.cbValid 1 (by decide)
  have hvc2 : Mem.valid_block m7 (cb 2).2 := hb.cbValid 2 (by decide)
  -- the frames: `A` from the initial memory, `B` from the entry
  have U01 : Unch m₀ m1 (fun z => ¬ Mem.valid_block m₀ z ∨ z ∈ [bopt, D.wsP, D.wsS]) :=
    (hC.u0.trans (hC.u1.mono fun z hz => .inr (.inr (.inr fun h => hz (hg0 _ h))))).mono
      fun z hz => by
        rcases hz with h | h | h | h
        · exact .inr (by simp [h])
        · exact .inr (by simp [h])
        · exact .inr (by simp [h])
        · exact .inl h
  have hvO1 : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m1 z := fun z h => hg1 _ (hg0 _ h)
  have B7 := hb.frame
  have A7 := fam U01 B7 (fun z h => h.elim (fun h => .inl fun hv => h (hvO1 _ hv)) .inr)
  -- the allocations of `fixedpts` and `active`
  have c1 := hB.caps 1 (by simp [allocDsG])
  have c2 := hB.caps 2 (by simp [allocDsG])
  have d1 := hb.dyn 1 (by simp [allocDsG])
  have d2 := hb.dyn 2 (by simp [allocDsG])
  have z1 := hb.zeros 1 (by simp [allocDsG]) (by decide)
  simp only [allocDsG, List.getElem_cons_zero, List.getElem_cons_succ] at c1 c2 d1 d2 z1
  have p1 : 0 < (cb 1).1 := by omega
  have p2 : 0 < (cb 2).1 := by omega
  -- the new blocks are none of `D`'s globals
  have hNG : ∀ x ∈ topNew (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp,
      bo, bst, bc, capD, bD⟩, C, L, Lw, Em⟩ : TopIn ge O n) bI cb, x ∉ D.globs :=
    fun x hx h => hB.fresh x hx (hI.globsValid x h)
  have hgbc : bc ∉ D.globs := hNG _ (by top_mem)
  have hgbI : bI ∉ D.globs := hNG _ (by top_mem)
  have hgbo : bopt ∉ D.globs := hC.ext_globs (by top_mem)
  have hwbo : bo ∉ D.wglobs := fun h => hNG _ (by top_mem) (D.wglobs_sub _ h)
  have hwbst : bst ∉ D.wglobs := fun h => hNG _ (by top_mem) (D.wglobs_sub _ h)
  have hwc1 : (cb 1).2 ∉ D.wglobs := fun h => hNG _ (by top_mem) (D.wglobs_sub _ h)
  have hW7 := hb.work
  have hnW7 := hb.noWork
  have hTab7 := hb.tables
  have hET7 := hb.etables
  -- `g`, `canong`, `initstatus` and `init`
  refine wp_tInitG D G gl (bg := bg) (bc := bc) (bl := bl) (bp := bp) (bopt := bopt) (bA := (cb 2).2)
    (lofs := Ptrofs.zero) (pofs := Ptrofs.zero)
    (M := M)
    (by rw [hL7 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL7 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL7 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL7 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL7 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    hb.disp
    (A7.access _ _ _ _ (by tgn) (hI.nauty.ptrs0 E.g (by simp [ptrs0G])).writable)
    (A7.access _ _ _ _ (by tgn) (hI.nauty.ptrs0 E.canong (by simp [ptrs0G])).writable)
    (B7.access _ _ _ _ (by tgn) hC.bIfree)
    (Facts.get hb.opts (c := .Mint32) (b := E.doschreier) (v := .Vint (ir 0)) (by simp [optFactsG]))
    ⟨d2.ptr p2, d2.bpW⟩ hb.mm hb.nn hb.options.getcanon
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by tgn, by tgn, by tgn, hnW7 _⟩)
    (by tgn)
    (fun b o h => (Keep.unch A7 (ReadOnlyG.notA hB (hI.initp b o h))).perm _ _ (hI.initp b o h).perm)
    hC.graphOk ?_ ?_
  · intro m' hu' hg'
    have hWm' := D.work_unch hW7 hu' (fun z hz => by have hzg := D.wglobs_sub z hz; tgn)
      (fun z hz => absurd hz (hnW7 z)) hg'
    refine ⟨⟨hWm'.1, D.tables_unch hTab7 hu' (fun z hzg _ => by tgn),
      hET7.unch hu' (by tgn) (by tgn) (by tgn), hn0, (by omega), hM0, hMl', hnM⟩,
      D.graph_unch hb.graph hu' (fun z hzG => by
        have hz0 := (hC.fresh z (List.mem_append_left _ hzG)).1; tgn), hL.pre_unch hb.cpre hu' (by tgn),
      ⟨?_, ?_, fun z _ h => hnW7 z (hWm'.2 z h), ?_, ?_⟩⟩
    · rw [List.pairwise_append]
      refine ⟨(List.pairwise_append.1 hC.pw).1, ?_, ?_⟩
      · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ .nil))
        · intro a ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl <;> tgn
        · intro a ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl <;> tgn
        · intro a ha; simp at ha
      · intro z hzG y hy
        have hz0 := (hC.fresh z (List.mem_append_left _ hzG)).1
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> tgn
    · intro z hz
      rw [List.mem_append] at hz
      rcases hz with hzG | hz
      · exact hg' _ (hg17 _ (hg1 _ (hC.fresh _ (List.mem_append_left _ hzG)).2))
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> tgn
    · intro z hz
      rw [List.mem_append] at hz
      rcases hz with hzG | hz
      · exact fun hzg => (hC.fresh _ (List.mem_append_left _ hzG)).1 (hI.globsValid _ hzg)
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> tgn
    · intro z hz
      rw [List.mem_append] at hz
      rcases hz with hzG | hz
      · have hz0 := (hC.fresh z (List.mem_append_left _ hzG)).1
        exact ⟨by tgn, by tgn, by tgn⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> exact ⟨by tgn, by tgn, by tgn⟩
  intro m8 cl hg8 hc8 hi8 hfi8 hcr8 hcb8 hpw8 hu8 hWk8 hWm8 hgv8
  have F7 : Unch m7 m8 (fun z => ¬ Mem.valid_block m7 z ∨ z ∈ [E.g, E.canong, bI, bc] ++ D.wglobs) :=
    hu8.mono fun z h => by
      rcases h with rfl | rfl | rfl | ⟨-, rfl | h | h | h⟩
      · exact .inr (by simp)
      · exact .inr (by simp)
      · exact .inr (by simp)
      · exact .inr (by simp)
      · exact .inr (List.mem_append_right _ h)
      · exact absurd h (hnW7 z)
      · exact .inl h
  have hL8 : ∀ x ∈ pars, PTree.get x (PTree.set (idOf 732) nullArg le7) = PTree.get x nT :=
    fun x hx => by rw [PTree.gso _ _ (by rintro rfl; revert hx; decide), hL7 x hx]
  -- the store's blocks: `canong`'s or new
  have hcz : ∀ z ∈ D.canonBlocks cl bc, z = bc ∨ ¬ Mem.valid_block m7 z := by
    intro z hz
    by_cases h0 : D.init = Vnullptr
    · rw [hL.null_blocks h0] at hz
      exact .inl (List.mem_singleton.1 hz)
    · exact hcb8 h0 z hz
  -- `orbits`
  obtain ⟨ov, hob⟩ := hC.orbits
  refine wp_tOrbits (bo := bo) (n := n) (v := ov) hn6
    ((Facts.get hb.opts (c := .Mint64) (b := E.orbits) (v := .Vptr bo Ptrofs.zero)
      (by simp [optFactsG])).unch F7 (by tgn))
    (hb.nn.unch F7 (by tgn)) (((hob.unch hC.u1 (by tgn)).unch B7 (by tgn)).unch F7 (by tgn))
    ⟨by tgn, by tgn⟩ ?_
  intro le9 m9 horb9 hu9 hgv9 hle9
  have F8 : Unch m7 m9 (fun z => (¬ Mem.valid_block m7 z ∨ z ∈ [E.g, E.canong, bI, bc] ++ D.wglobs)
    ∨ z = bo) := Unch.trans_or F7 hu9
  have hL9 : ∀ x ∈ pars, PTree.get x le9 = PTree.get x nT := fun x hx => by
    rw [hle9 x (by rintro rfl; revert hx; decide), hL8 x hx]
  -- the search's locations
  let S : SLoc := topS (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo,
    bst, bc, capD, bD⟩, C, L, Lw, Em⟩ : TopIn ge O n) cb
  have hsb : S.sb = 0 := rfl
  have hR7 : Mem.range_perm m7 bst (zOfInt 0) (zOfInt 88) .Cur .Freeable :=
    rperm_unch B7 (by tgn) (rperm_unch hC.u1 (by tgn) hC.stR)
  have hR9 : Mem.range_perm m9 bst (zOfInt 0) (zOfInt 88) .Cur .Freeable :=
    rperm_unch F8 (by tgn) hR7
  have hst7 : PtrAt m7 E.stats (.Vptr bst Ptrofs.zero) :=
    Facts.get hb.opts (c := .Mint64) (b := E.stats) (v := .Vptr bst Ptrofs.zero)
      (by simp [optFactsG])
  -- the statistics and `fixedpts`
  refine wp_tStats (S := S) (n := n) (M := M) (bF := (cb 1).2) rfl (hst7.unch F8 (by tgn)) hR9
    (by omega) (hb.nn.unch F8 (by tgn)) (hb.mm.unch F8 (by tgn)) hM0 (by omega)
    (by rw [F8.load _ _ _ (by tgn)]; exact d1.ptr p1)
    ((arr_of_dyn d1 z1 p1 .Mint64 rfl rfl _ rfl _ c1).unch F8 (by tgn))
    (F8.access _ _ _ _ (by tgn)
      (A7.access _ _ _ _ (by tgn) (hI.nauty.ints0 E.noncheaplevel (by simp [ints0G])).writable))
    (F8.access _ _ _ _ (by tgn)
      (A7.access _ _ _ _ (by tgn) (hI.nauty.ints0 E.eqlevCanon (by simp [ints0G])).writable))
    ⟨by tgn, by tgn, by tgn, by tgn, by tgn, by tgn, by tgn⟩ ⟨by tgn, by tgn, by tgn, by tgn⟩ ?_
  intro le10 m10 s0 s8 s12 s16 s24 s32 s40 s48 s56 hfw10 hnc10 hel10 hacc10 hkF10 hu10 hgv10 hle10
  have F9 := Unch.trans_or F8 hu10
  have hL10 : ∀ x ∈ pars, PTree.get x le10 = PTree.get x nT := fun x hx => by
    rw [hle10 x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide), hL9 x hx]
  -- the workspace
  refine wp_tWork (S := S) (M := M) (bD := bD) rfl
    (by rw [hL10 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL10 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    hM0 (by omega) (hb.mm.unch F9 (by tgn)) (hst7.unch F9 (by tgn))
    (hacc10 _ _ _ (va88 hR9 .Mint32 20 (by decide) (by decide) ⟨zOfInt 5, rfl⟩))
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h|h|h|h|h|h|h <;> subst h
      all_goals first
        | (refine F9.access _ _ _ _ (by tgn) (A7.access _ _ _ _ (by tgn)
            (hI.nauty.ints0 _ ?_).writable); simp [ints0G]; done)
        | (refine F9.access _ _ _ _ (by tgn) (A7.access _ _ _ _ (by tgn)
            (hI.nauty.ptrs0 _ ?_).writable); simp [ptrs0G]; done))
    ⟨by tgn, by tgn, by tgn, by tgn, by tgn, by tgn, by tgn, by tgn, by tgn⟩ ?_
  intro le11 m11 hws11 hwt11 hfm11 herr11 hnsp11 hisl11 hiss11 hiap11 hacc11 hfk11 hu11 hgv11 hle11
  -- the steps after `init`
  have H : Unch m8 m11 (fun z => z ∈ [bo, bst, (cb 1).2, E.noncheaplevel, E.eqlevCanon,
      E.workspace, E.worktop, E.fmptr, E.needshortprune, E.invarsuclevel, E.invsuccesses,
      E.invapplics]) :=
    ((hu9.mono fun z h => by subst h; top_mem).trans
      (hu10.mono fun z h => by rcases h with rfl | rfl | rfl | rfl <;> top_mem)).trans
      (hu11.mono fun z h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> top_mem)
  have F10 := Unch.trans_or F7 H
  have hgv711 : ∀ z, Mem.valid_block m7 z → Mem.valid_block m11 z :=
    fun z h => hgv11 _ (hgv10 _ (hgv9 _ (hgv8 _ h)))
  have hWk11 := D.work_unch hWk8 H (fun z hz => by have hzg := D.wglobs_sub z hz; tgn)
    (fun z hz => by
      rcases hWm8 z hz with h | h
      · exact absurd h (hnW7 z)
      · tgn) (fun z h => hgv11 _ (hgv10 _ (hgv9 _ h)))
  have hfr : Unch m7 m11 (fun z => ¬ Mem.valid_block m7 z ∨ z ∈ writesB
      (⟨D, ⟨G, gl, lab0, ends, c0, gens, M, bopt, bout, bua, bdg, bg, bl, bp, bo, bst, bc, capD, bD⟩,
        C, L, Lw, Em⟩ : TopIn ge O n) bI cb) :=
    F10.mono fun z h => by
      rcases h with (h | h) | h
      · exact .inl h
      · refine .inr ?_
        simp only [writesB, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
        rcases h with (rfl | rfl | rfl | rfl) | h <;> simp [*]
      · refine .inr ?_
        simp only [writesB, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  simp only [hsb, Int.zero_add] at s0 s8 s12 s16 s24 s32 s40 s48 s56 herr11 hacc11 hfk11
  refine hk cl le11 m11
    { prev := hb
      frame := hfr
      grow := hgv711
      temps := fun x hx => by
        rw [hle11 x (by rintro rfl; revert hx; decide), hL10 x hx]
      numcells := by
        rw [hle11 _ (by decide), hle10 _ (by decide) (by decide), hle9 _ (by decide),
          PTree.gso _ _ (by decide)]
        exact hb.numcells
      g := hg8.unch H (by tgn)
      canong := hc8.unch H (by tgn)
      initstatus := hi8.unch H (by tgn)
      bIfree := H.access _ _ _ _ (by tgn) hfi8
      canon := D.canon_unch hcr8 H (fun z hz => by
        rcases hcz z hz with rfl | hz'
        · tgn
        · tgn)
      canonNew := hcb8
      canonPw := fun h0 => ⟨(hpw8 h0).1, fun z hz hw => (hpw8 h0).2 z hz (hWk11.2 z hw)⟩
      work := hWk11.1
      workNew := fun z hz => by
        rcases hWm8 z (hWk11.2 z hz) with h | h
        · exact absurd h (hnW7 z)
        · exact h
      tables := D.tables_unch (D.tables_unch hTab7 F7 (fun z hzg hnw => by tgn)) H
        (fun z hzg hnw => by tgn)
      orbits := (horb9.unch hu10 (by tgn)).unch hu11 (by tgn)
      grpsize1 := hfk11 _ _ _ (.inl (by decide)) s0
      grpsize2 := hfk11 _ _ _ (.inl (by decide)) s8
      numorbits := hfk11 _ _ _ (.inl (by decide)) s12
      numgenerators := hfk11 _ _ _ (.inl (by decide)) s16
      errstatus := herr11
      numnodes := hfk11 _ _ _ (.inr (by decide)) s24
      numbadleaves := hfk11 _ _ _ (.inr (by decide)) s32
      maxlevelW := hacc11 _ _ _ s40
      tctotal := hfk11 _ _ _ (.inr (by decide)) s48
      canupdates := hfk11 _ _ _ (.inr (by decide)) s56
      stPerm := rperm_acc hacc11 (rperm_acc hacc10 hR9)
      fixedpts := hfw10.unch hu11 (by tgn)
      dynF := d1.keep F10 (by tgn) (by tgn) (fun _ =>
        (((Keep.unch F7 (by tgn)).trans (Keep.unch hu9 (by tgn))).trans hkF10).trans
          (Keep.unch hu11 (by tgn)))
      noncheaplevel := hnc10.unch hu11 (by tgn)
      eqlevCanon := hel10.unch hu11 (by tgn)
      workspace := hws11
      worktop := hwt11
      fmptr := hfm11
      needshortprune := hnsp11
      invarsuclevel := hisl11
      invsuccesses := hiss11
      invapplics := hiap11 }

end Generic

end NautyVerified.Proofs.Top
