import NautyVerified.Proofs.SparseHarness.Graph
import NautyVerified.Proofs.Sparsenauty.Satisfies

/-!
# `sparse_main` after its allocations

`wp_restS`: once `main` has its three locals (`stats`, `sg`, `canong`) and
its four zero-filled arrays (all fresh since the initial memory), the
colour loop, the graph input, the partition, the options and the
`sparsenauty` call read the rest of the input and write
`gensWords gens n ++ outWordsS G`, given `sparsenautySpec` for the call.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Harness (tv IOEnv forT prefixArr Reads colourBodyT wp_coloursG partT wp_partG
  ints_prefixArr_zero colours colours_length keyOf_bound NewIn)
open NautyVerified.Proofs.Search (Emits gensWords)
open NautyVerified.Proofs.Sparse (sgTy)
open NautyVerified.Proofs.Dispatch (Arrs sparseGraphRep)
open NautyVerified.Proofs.Top (sparseProg)
open Hex.GraphIso

/-- `main` after its allocations. -/
abbrev restS : statement :=
  .Ssequence (sk (.Sset sparse.id.maxc (ci 0 tint)))
    (.Ssequence (forT sparse.id.i (tv sparse.id.n) (colourBodyT (idOf 708)))
      (graphS (partT (idOf 725) (optsS (.Ssequence (sk callS) tailS)))))

theorem ne_of_new {m : mem} {x y : block} (hx : Mem.valid_block m x) (hy : ¬ Mem.valid_block m y) :
    x ≠ y := fun h => hy (h ▸ hx)

theorem sgInit_unch {m m' : mem} {S : block → Prop} {b : block} (h : Sparse.Init.SgInit m b Ptrofs.zero)
    (hu : Unch m m' S) (hb : ¬ S b) : Sparse.Init.SgInit m' b Ptrofs.zero :=
  ⟨hu.access _ _ _ _ hb h.ndeW, hu.access _ _ _ _ hb h.nvW, by rw [hu.load _ _ _ hb]; exact h.w,
    by rw [hu.load _ _ _ hb]; exact h.v, by rw [hu.load _ _ _ hb]; exact h.d,
    by rw [hu.load _ _ _ hb]; exact h.e, hu.access _ _ _ _ hb h.vW, hu.access _ _ _ _ hb h.dW,
    hu.access _ _ _ _ hb h.eW, by rw [hu.load _ _ _ hb]; exact h.vlen,
    by rw [hu.load _ _ _ hb]; exact h.dlen, by rw [hu.load _ _ _ hb]; exact h.elen,
    hu.access _ _ _ _ hb h.vlenW, hu.access _ _ _ _ hb h.dlenW, hu.access _ _ _ _ hb h.elenW⟩

theorem sparseGraphRep_unch {n : Nat} {m m' : mem} {S : block → Prop} {gl : Arrs} {bg : block}
    {g : Hex.GraphIso.Nauty.Sparse.Graph n} (h : sparseGraphRep m gl bg Ptrofs.zero g) (hu : Unch m m' S)
    (hb : ∀ z ∈ [bg, gl.bv, gl.bd, gl.be], ¬ S z) : sparseGraphRep m' gl bg Ptrofs.zero g := by
  obtain ⟨G, hG, hat, hrd, hf⟩ := h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hb
  exact ⟨G, hG, hat.unch hu hb.1 hb.2.1 hb.2.2.1 hb.2.2.2, hu.access _ _ _ _ hb.2.2.2 hrd, hf.unch hu hb.1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem wp_restS {n k : Nat} (G : Sparse.Colored n k) (gens : List (Array Nat)) (io : IOEnv sparseGe)
    (hn0 : 0 < n) (hmax : n ≤ 65536) (hk : k < 2147483648)
    (hE : 4 * G.graph.neighbors.size < 2 ^ 62)
    (hsn : ∀ gl bg bl bp bo bst bc, Satisfies Statement.xi sparseGe (.Internal sparse.fn.sparsenauty)
      (Sparsenauty.sparsenautySpec G gens gl bg bl bp bo bst bc))
    {Q : Post} {e : env} {le : temp_env} {m₀ m : mem} {bst bsg bc bcol bl bp bo : block}
    (hm₀ : Genv.init_mem sparseProg = some m₀)
    (hu : Unch m₀ m (fun z => ¬ Mem.valid_block m₀ z))
    (hgrow : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m z)
    (hnew : ∀ z ∈ [bst, bsg, bc, bcol, bl, bp, bo], NewIn m₀ m z)
    (hdist : [bst, bsg, bc, bcol, bl, bp, bo].Pairwise (· ≠ ·))
    (hfst : Mem.range_perm m bst (zOfInt 0) (zOfInt 88) .Cur .Freeable)
    (hfsg : Mem.range_perm m bsg (zOfInt 0) (zOfInt 80) .Cur .Freeable)
    (hfc : Mem.range_perm m bc (zOfInt 0) (zOfInt 80) .Cur .Freeable)
    (hst : PTree.get dense.id.stats e = some (bst, Tstruct dense.id.«_1024» noattr))
    (hsg : PTree.get sparse.id.sg e = some (bsg, sgTy))
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy))
    (hEn : ∀ x, x ≠ sparse.id.canong → x ≠ sparse.id.sg → x ≠ dense.id.stats → PTree.get x e = none)
    (hfree : ∀ m', Mem.range_perm m' bsg (zOfInt 0) (zOfInt 80) .Cur .Freeable →
      Mem.range_perm m' bc (zOfInt 0) (zOfInt 80) .Cur .Freeable →
      Mem.range_perm m' bst (zOfInt 0) (zOfInt 88) .Cur .Freeable →
      ∃ m'', Mem.free_list m' (blocks_of_env sparseGe e) = some m'')
    {W : Nat → List Int} {o : Nat}
    (hW : IO.SegsFor W o ((colours G.toDense).map (fun c : Nat => (c : Int)) ++
        ((degs G.graph).map (fun c : Nat => (c : Int)) ++ (nbrList G.graph).map (fun c : Nat => (c : Int)))))
    (hn : PTree.get sparse.id.n le = some (.Vint (ir n)))
    (hcol : PTree.get sparse.id.colour le = some (.Vptr bcol Ptrofs.zero))
    (hlab : PTree.get sparse.id.lab le = some (.Vptr bl Ptrofs.zero))
    (hptn : PTree.get sparse.id.ptn le = some (.Vptr bp Ptrofs.zero))
    (horb : PTree.get sparse.id.orbits le = some (.Vptr bo Ptrofs.zero))
    (hcz : ArrayAt m .Mint32 bcol 0 (fun _ => .Vint (ir 0)) n)
    (hlz : ArrayAt m .Mint32 bl 0 (fun _ => .Vint (ir 0)) n)
    (hpz : ArrayAt m .Mint32 bp 0 (fun _ => .Vint (ir 0)) n)
    (hoz : ArrayAt m .Mint32 bo 0 (fun _ => .Vint (ir 0)) n)
    (hQ : ∀ t1 t2 m', Reads W o t1 ((colours G.toDense).map (fun c : Nat => (c : Int)) ++
        ((degs G.graph).map (fun c : Nat => (c : Int)) ++ (nbrList G.graph).map (fun c : Nat => (c : Int)))) →
      Emits t2 (gensWords gens n ++ outWordsS G) → Q.ret (t1 ++ t2) (.Vint (ir 0)) m') :
    Wp Statement.xi sparseGe sparse.fn.main restS Q e le m := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hnew
  obtain ⟨nst, nsg, nc, ncol, nl, np, no⟩ := hnew
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hdist
  obtain ⟨⟨d01, d02, d03, d04, d05, d06⟩, ⟨d12, d13, d14, d15, d16⟩, ⟨d23, d24, d25, d26⟩,
    ⟨d34, d35, d36⟩, ⟨d45, d46⟩, d56, -⟩ := hdist
  have hN : n < 2147483648 := by omega
  have hvo : Mem.valid_block m₀ Sparsenauty.Block.options := Sparsenauty.valid_init hm₀ (by decide)
  have he : PTree.get dense.id.nv_read e = none := hEn _ (by decide) (by decide) (by decide)
  have hw : PTree.get dense.id.nv_write e = none := hEn _ (by decide) (by decide) (by decide)
  have hz : PTree.get dense.id.nauty_zalloc e = none := hEn _ (by decide) (by decide) (by decide)
  -- maxc = 0; the colours
  wp_seqs
  refine wp_setE (by rfl) ?_
  simp only [seqPost, Post.after, E0_append]
  apply wp_seq
  have hcs : ∀ j < n, (colours G.toDense)[j]! < 2147483648 := fun j hj => by
    have := keyOf_bound G.toDense hj; simp only [Harness.keyOf] at this; omega
  refine wp_coloursG io (idOf 708) (by decide) (by decide) (by decide) (by decide) (colours G.toDense)
    (colours_length _) hN hcs hW.left he (by rw [temps_gso _ _ (by decide)]; exact hcol)
    (by rw [temps_gso _ _ (by decide)]; exact hn) (temps_gss _ _ _)
    (hcz.congr (ints_prefixArr_zero _ n)) fun t1 le1 m1 hr1 hca1 hu1 hg1 hmx1 ho1 => ?_
  simp only [seqPost, Post.after]
  have hle1 : ∀ x, x ≠ sparse.id.i → x ≠ sparse.id.maxc → x ≠ idOf 708 →
      PTree.get x le1 = PTree.get x le := fun x h1 h2 h3 => by rw [ho1 x h1 h2 h3, temps_gso _ _ h2]
  -- the graph
  have hU1 : ∀ {z}, z ≠ bcol → ¬ (z = bcol) := fun h h' => h h'
  have hgsg1 : SgAt m1 bsg (fun _ => none) := sgAt_perm (Harness.Unch.range_perm hu1 d13 hfsg)
  have hgc1 : SgAt m1 bc (fun _ => none) := sgAt_perm (Harness.Unch.range_perm hu1 d23 hfc)
  refine wp_graphS G io hn0 hN hE he hz hsg hcg d12 hgsg1 hgc1
    (by rw [hle1 _ (by decide) (by decide) (by decide)]; exact hn) hW.right
    fun t2 le2 m2 bv bd be hr2 hout ho2 => ?_
  obtain ⟨hgr2, -, hsgi2, hfc2, hu2, hg2, hnew2, hd2⟩ := hout
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hnew2
  obtain ⟨nbv, nbd, nbe⟩ := hnew2
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hd2
  obtain ⟨⟨dvd, dve⟩, dde, -⟩ := hd2
  have hle2 : ∀ x, x ≠ sparse.id.i → x ≠ sparse.id.maxc → x ≠ idOf 708 → GraphTemp x →
      PTree.get x le2 = PTree.get x le := fun x h1 h2 h3 h4 => by rw [ho2 x h4, hle1 x h1 h2 h3]
  have hm1 : ∀ z, Mem.valid_block m z → Mem.valid_block m1 z := hg1
  -- blocks valid in `m1` are not the graph's arrays
  have vcol1 : Mem.valid_block m1 bcol := hg1 _ ncol.2
  have vl1 : Mem.valid_block m1 bl := hg1 _ nl.2
  have vp1 : Mem.valid_block m1 bp := hg1 _ np.2
  have vo1 : Mem.valid_block m1 bo := hg1 _ no.2
  have vst1 : Mem.valid_block m1 bst := hg1 _ nst.2
  have vsg1 : Mem.valid_block m1 bsg := hg1 _ nsg.2
  have vc1 : Mem.valid_block m1 bc := hg1 _ nc.2
  have hcol2 := hca1.unch hu2 (by
    rintro (h | h | h); exact d13 h.symm; exact d23 h.symm; exact h vcol1)
  have hlz2 := (hlz.unch hu1 d34.symm).unch hu2 (by
    rintro (h | h | h); exact d14 h.symm; exact d24 h.symm; exact h vl1)
  have hpz2 := (hpz.unch hu1 d35.symm).unch hu2 (by
    rintro (h | h | h); exact d15 h.symm; exact d25 h.symm; exact h vp1)
  -- the partition
  have hp0 := Nauty.Sparse.initialPartition_eq G
  refine wp_partG G.toDense (idOf 725) (by decide) (by decide) (by decide) (by decide) (by decide) _
    hn0 hN hk
    (by rw [hle2 _ (by decide) (by decide) (by decide) (by decide)]; exact hcol)
    (by rw [hle2 _ (by decide) (by decide) (by decide) (by decide)]; exact hlab)
    (by rw [hle2 _ (by decide) (by decide) (by decide) (by decide)]; exact hptn)
    (by rw [hle2 _ (by decide) (by decide) (by decide) (by decide)]; exact hn)
    (by rw [ho2 _ (by decide)]; exact hmx1) hcol2 hlz2 hpz2 d34.symm d35.symm d45
    fun le3 m3 hla3 hpa3 hu3 hg3 ho3 => ?_
  rw [← hp0] at hla3 hpa3
  -- the options
  have vm₀ : ∀ {z}, Mem.valid_block m₀ z → Mem.valid_block m1 z := fun hz => hg1 _ (hgrow _ hz)
  have hu03 : Unch m₀ m3 (fun z => ¬ Mem.valid_block m₀ z) :=
    hu.trans <| (hu1.mono fun z hz => hz ▸ ncol.1).trans <|
      (hu2.mono fun z hz => by
        rcases hz with rfl | rfl | hz
        · exact nsg.1
        · exact nc.1
        · exact fun h => hz (vm₀ h)).trans
      (hu3.mono fun z hz => hz.elim (fun h => h ▸ nl.1) (fun h => h ▸ np.1))
  refine wp_optsS (hEn _ (by decide) (by decide) (by decide)) (hEn _ (by decide) (by decide) (by decide))
    (hEn _ (by decide) (by decide) (by decide)) (optionsInit_sparse hm₀) hu03 hvo
    fun m4 hopt hu4 hg4 => ?_
  have nop : ∀ {z}, ¬ Mem.valid_block m₀ z → ¬ z = Sparsenauty.Block.options := fun hz h => hz (h ▸ hvo)
  have hle3 : ∀ x, x ≠ sparse.id.c → x ≠ sparse.id.j → x ≠ sparse.id.pos → x ≠ sparse.id.i →
      x ≠ idOf 725 → x ≠ sparse.id.maxc → x ≠ idOf 708 → GraphTemp x →
      PTree.get x le3 = PTree.get x le := fun x h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [ho3 x h1 h2 h3 h4 h5, hle2 x h4 h6 h7 h8]
  -- frames for the caller's blocks
  have nbl3 : ∀ {z}, z ≠ bl → z ≠ bp → ¬ (z = bl ∨ z = bp) := fun h1 h2 h => h.elim h1 h2
  have v1₀ : ∀ {z}, ¬ Mem.valid_block m z → ¬ Mem.valid_block m₀ z := fun h h' => h (hgrow _ h')
  have nbv₀ : ¬ Mem.valid_block m₀ bv := fun h => nbv.1 (vm₀ h)
  have nbd₀ : ¬ Mem.valid_block m₀ bd := fun h => nbd.1 (vm₀ h)
  have nbe₀ : ¬ Mem.valid_block m₀ be := fun h => nbe.1 (vm₀ h)
  have dvl : bv ≠ bl := fun h => nbv.1 (h ▸ vl1)
  have dvp : bv ≠ bp := fun h => nbv.1 (h ▸ vp1)
  have ddl : bd ≠ bl := fun h => nbd.1 (h ▸ vl1)
  have ddp : bd ≠ bp := fun h => nbd.1 (h ▸ vp1)
  have del : be ≠ bl := fun h => nbe.1 (h ▸ vl1)
  have dep : be ≠ bp := fun h => nbe.1 (h ▸ vp1)
  have dvo : bv ≠ bo := fun h => nbv.1 (h ▸ vo1)
  have ddo : bd ≠ bo := fun h => nbd.1 (h ▸ vo1)
  have deo : be ≠ bo := fun h => nbe.1 (h ▸ vo1)
  have dvst : bv ≠ bst := fun h => nbv.1 (h ▸ vst1)
  have ddst : bd ≠ bst := fun h => nbd.1 (h ▸ vst1)
  have dest : be ≠ bst := fun h => nbe.1 (h ▸ vst1)
  have dvc : bv ≠ bc := fun h => nbv.1 (h ▸ vc1)
  have ddc : bd ≠ bc := fun h => nbd.1 (h ▸ vc1)
  have dec : be ≠ bc := fun h => nbe.1 (h ▸ vc1)
  have dvsg : bv ≠ bsg := fun h => nbv.1 (h ▸ vsg1)
  have ddsg : bd ≠ bsg := fun h => nbd.1 (h ▸ vsg1)
  have desg : be ≠ bsg := fun h => nbe.1 (h ▸ vsg1)
  have hgr4 := sparseGraphRep_unch (sparseGraphRep_unch hgr2 hu3 (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨nbl3 d14 d15, nbl3 dvl dvp, nbl3 ddl ddp, nbl3 del dep⟩)) hu4 (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨nop nsg.1, nop nbv₀, nop nbd₀, nop nbe₀⟩)
  have hla4 := hla3.unch hu4 (nop nl.1)
  have hpa4 := hpa3.unch hu4 (nop np.1)
  have hoz4 := (((hoz.unch hu1 d36.symm).unch hu2 (by
      rintro (h | h | h); exact d16 h.symm; exact d26 h.symm; exact h vo1)).unch hu3
      (nbl3 d46.symm d56.symm)).unch hu4 (nop no.1)
  have hsgi4 := sgInit_unch (sgInit_unch hsgi2 hu3 (nbl3 d24 d25)) hu4 (nop nc.1)
  have hfc4 := Harness.Unch.range_perm hu4 (nop nc.1) (Harness.Unch.range_perm hu3 (nbl3 d24 d25) hfc2)
  have hfst4 := Harness.Unch.range_perm hu4 (nop nst.1) (Harness.Unch.range_perm hu3 (nbl3 d04 d05)
    (Harness.Unch.range_perm hu2 (by rintro (h | h | h); exact d01 h; exact d02 h; exact h vst1)
      (Harness.Unch.range_perm hu1 d03 hfst)))
  have hv4 : ∀ z, Mem.valid_block m z → Mem.valid_block m4 z := fun z hz => hg4 _ (hg3 _ (hg2 _ (hg1 _ hz)))
  have hv24 : ∀ z, Mem.valid_block m2 z → Mem.valid_block m4 z := fun z hz => hg4 _ (hg3 _ hz)
  have hu04 : Unch m₀ m4 (fun z => z = Sparsenauty.Block.options ∨ ¬ Mem.valid_block m₀ z) :=
    (hu03.mono fun _ h => .inr h).trans (hu4.mono fun _ h => .inl h)
  -- the call
  refine wp_callS G gens ⟨bv, Ptrofs.zero, bd, Ptrofs.zero, be, Ptrofs.zero⟩ rfl io
    (hsn _ bsg bl bp bo bst bc) hn0 hN hst hsg hcg hw (hEn _ (by decide) (by decide) (by decide))
    (hEn _ (by decide) (by decide) (by decide))
    (by rw [hle3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hn)
    (by rw [hle3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hlab)
    (by rw [hle3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hptn)
    (by rw [hle3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact horb)
    ⟨rfl, ⟨m₀, hm₀, hu04, fun z hz => hg4 _ (hg3 _ (hg2 _ (vm₀ hz))), ?_⟩, hopt, hgr4, hE, hla4, hpa4,
      ⟨_, hoz4⟩, ⟨hsgi4, by decide, hfc4⟩, Mem.perm_implies _ _ _ _ _ _ (hfc4 (zOfInt 0) ⟨by change intOfZ _ ≤ intOfZ _; omega,
        by change intOfZ _ < intOfZ _; rw [intOfZ_zOfInt, intOfZ_zOfInt]; omega⟩)
        (.perm_any_N _), hfst4, ?_, hn0, hmax⟩ hfree ?_
  · show ∀ z ∈ [bsg, bv, bd, be, bl, bp, bo, bst, bc], ¬ Mem.valid_block m₀ z ∧ Mem.valid_block m4 z
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨nsg.1, hv4 _ nsg.2⟩, ⟨nbv₀, hv24 _ nbv.2⟩, ⟨nbd₀, hv24 _ nbd.2⟩, ⟨nbe₀, hv24 _ nbe.2⟩,
      ⟨nl.1, hv4 _ nl.2⟩, ⟨np.1, hv4 _ np.2⟩, ⟨no.1, hv4 _ no.2⟩, ⟨nst.1, hv4 _ nst.2⟩,
      ⟨nc.1, hv4 _ nc.2⟩⟩
  · show [bsg, bv, bd, be, bl, bp, bo, bst, bc].Pairwise (· ≠ ·)
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨dvsg.symm, ddsg.symm, desg.symm, d14, d15, d16, d01.symm, d12⟩,
      ⟨dvd, dve, dvl, dvp, dvo, dvst, dvc⟩, ⟨dde, ddl, ddp, ddo, ddst, ddc⟩, ⟨del, dep, deo, dest, dec⟩,
      ⟨d45, d46, d04.symm, d24.symm⟩, ⟨d56, d05.symm, d25.symm⟩, ⟨d06.symm, d26.symm⟩, d02, fun _ h => h.elim⟩
  · intro t m' hem
    simp only [Post.after]
    rw [← trace_append_assoc]
    exact hQ _ _ m' (hr1.append hr2) hem

end NautyVerified.Proofs.SparseHarness
