import NautyVerified.Proofs.RefineCore.C.BodyWalk
import NautyVerified.Proofs.RefineCore.C.Ghost
import NautyVerified.Proofs.RefineCore.C.Loads
import NautyVerified.Proofs.RefineCore.C.Trivial
import NautyVerified.Proofs.RefineCore.C.Loop

/-!
# `refine_core`'s prelude

`wp_corePrelude`: from `refine_core`'s entry (`CorePre`, `r = &bR[0]`), the field loads, the
zeroing of the work arrays, `posp = bucket + (n + 2)`, the entry walk (`wp_entryWalk`),
`longcode = *numcells; split1 = -1; hint = 0; maxpos = 0;` and the self-copy of `active` and
`workset` leave what the main loop needs: `DoneK` and `XC` for `refine`'s initial state
`st₀ = initSt …`, the ghost `Ghost n L s₀ st₀` with `RefineCore.Inv` for the model state
`s₀` that `RefineCore.run` hands to its main loop (`RefineCore.entryLoop`), and the
byte-level frame `AgreesB` from the entry memory through any regions `ls` that contain the
written ones. `sE` is the model's entry state (the decoding of the entry bytes), given by
what it holds.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc
open NautyVerified.Hybrid.Footprint (AgreesB InWritten PlainV)
open NautyVerified.Proofs.Set (sk longs)
open NautyVerified.Spec Hex.GraphIso.Nauty
open NautyVerified.RefineCore (pospCF)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

theorem covers_union {ls : List Hybrid.Footprint.Loc} {b : block} {lo mid hi : Int}
    (h1 : Covers ls b lo mid) (h2 : Covers ls b mid hi) : Covers ls b lo hi := fun z a c => by
  by_cases h : intOfZ z < mid
  · exact h1 z a h
  · exact h2 z (by omega) c

/-- `r->triv`'s and `r->cells`' words are scratch words, writable. -/
theorem structOk_scratch {m : mem} {bR : block} (h : ScratchZero m bR) {o : ptrofs} (k w : Nat)
    (hk : k + w ≤ 41) (ho : intOfZ (Ptrofs.unsigned o) = ((88 + 8 * k : Nat) : Int)) :
    StructOk bR o w m := by
  intro i hi
  rw [ho, show ((88 + 8 * k : Nat) : Int) + ((8 * i : Nat) : Int) = ((88 + 8 * (k + i) : Nat) : Int) by
    push_cast; omega]
  exact (h (k + i) (by omega)).2

/-- The model state `RefineCore.run` hands to its main loop, from the scanned `count` and
`posp`. -/
def entrySt (P : RefineCore.Par) (sE : RefineCore.St) (ptn : Array Nat) (level : Nat)
    (cnt : Nat → Int) : RefineCore.St :=
  { RefineCore.init P sE with
    count := cnt
    posp := pospCF ptn level (RefineCore.init P sE).posp P.n
    longcode := (RefineCore.init P sE).numcells.toNat
    hint := 0
    maxpos := 0 }

theorem wp_corePrelude {Q : Post} {le : temp_env} {m : mem} {n : Nat} {L : Loc} {bR : block}
    {ctx : Ctx n} {lab ptn : Array Nat} {active : VSet n} {numcells : Nat}
    {aw : Nat → Lib.Integers.int64} {ls : List Hybrid.Footprint.Loc}
    (hr : KR bR le) (hpre : CorePre m L bR ctx lab ptn active numcells aw)
    (sE : RefineCore.St) (wsv : Nat → Lib.Integers.int64)
    (hws0 : ArrayAt m .Mint64 L.bS 0 (fun i => .Vlong (wsv i)) L.capS)
    (hlab : ∀ i < n, sE.lab i = (lab[i]! : Int)) (hptn : ∀ i < n, sE.ptn i = (ptn[i]! : Int))
    (hnc : sE.numcells = numcells)
    (hact : ∀ k < L.M, sE.active k = bv64 (aw k)) (hws : ∀ k < L.M, sE.workset k = bv64 (wsv k))
    (lc : (⟨L.bc, L.cofs, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (lW : (⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (lB : (⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (lP : (⟨L.bB, pospOfs n, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (lA : (⟨L.ba, L.aofs, 8 * L.M, true, true⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (lS : (⟨L.bS, Ptrofs.zero, 8 * L.M, true, true⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (hQ : ∀ le' m' (cnt : Nat → Int),
      RefineCore.entryLoop (parOf n L) sE = some (entrySt (parOf n L) sE ptn L.level cnt) →
      DoneK (KR bR) le' m' L ctx (initSt lab ptn active numcells) →
      XC n L bR m' (initSt lab ptn active numcells) →
      Ghost n L (entrySt (parOf n L) sE ptn L.level cnt) (initSt lab ptn active numcells) m' →
      RefineCore.Inv (parOf n L) L.level (entrySt (parOf n L) sE ptn L.level cnt)
        (initSt lab ptn active numcells) →
      AgreesB m ls m' → PlainAt m' L.bS (Ptrofs.unsigned Ptrofs.zero) (8 * L.M) →
      Unch m m' (L.writesAt bR) → Alloc.KeepA m m' →
      Wp xi ge dense.fn.refine_core (.Ssequence mainLoopC finishC) Q empty_env le' m') :
    Wp xi ge dense.fn.refine_core coreBody Q empty_env le m := by
  have hok := hpre.ok
  have hm := hpre.mem
  have hn0 := hok.n0
  have hnl := hok.nlt
  have hM1 := hok.M1
  have hMl := hok.Mlt
  have hcS := hpre.capS
  have hcB := hpre.capB
  have hcW := hok.capW
  have hN2 : 2 * n + 2 < 2147483648 := by have := hm.dB.capLt; omega
  have d := hok.wd
  have hok0 := hpre.stOk
  have hpsz : ptn.size = n := hok0.ptnSize
  have hlast : ptn[n - 1]! ≤ L.level := by
    have := hok0.ptnEnd; simp only [initSt] at this; rwa [hpsz] at this
  have hA : L.Apart bR := fun i h => hpre.apart _ (List.getElem_mem _)
  have u0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := unsigned_zero'
  -- the regions' covers
  have cvc : Covers ls L.bc (intOfZ (Ptrofs.unsigned L.cofs)) (intOfZ (Ptrofs.unsigned L.cofs) + 4 * n) :=
    fun z a c => covers_mem lc z a (by omega)
  have cvW : Covers ls L.bW 0 (4 * n) :=
    fun z a c => covers_mem lW z (by rw [u0]; omega) (by rw [u0]; omega)
  have cvB : Covers ls L.bB 0 (4 * (2 * n + 2)) := by
    have hpb := pospOfs_base (n := n) hok.nlt
    exact covers_union (mid := 4 * ((n + 2 : Nat) : Int))
      (fun z a c => covers_mem lB z (by rw [u0]; omega) (by rw [u0]; omega))
      (fun z a c => covers_mem lP z (by rw [hpb]; omega) (by rw [hpb]; omega))
  have cvA := covers_mem lA
  have cvS : Covers ls L.bS 0 (8 * L.M) :=
    fun z a c => covers_mem lS z (by rw [u0]; omega) (by rw [u0]; omega)
  -- the field loads
  refine wp_coreLoads hr hpre.fields ?_
  have t1 : ∀ z, PTree.get z (coreLoaded (n := n) L le) = PTree.get z (coreLoaded (n := n) L le) :=
    fun _ => rfl
  clear t1
  have ec : PTree.get dense.id.count (coreLoaded (n := n) L le) = some (.Vptr L.bc L.cofs) := by
    simp (config := {decide := true}) only [coreLoaded, temps_gso, temps_gss]
  have en : PTree.get dense.id.n (coreLoaded (n := n) L le) = some (.Vint (ir n)) := by
    simp (config := {decide := true}) only [coreLoaded, temps_gso, temps_gss]
  obtain ⟨cv, hcv⟩ := hm.cnt
  obtain ⟨-, ⟨wv, hwv⟩, -, ⟨bv, hbv⟩⟩ := hpre.words
  have hwv' := arr_prefix hwv hcW
  have hbv' := arr_prefix hbv hcB
  refine wp_zeroThenA hN2 ec en hcv hwv' (hm.dW.ptr (by omega)) hbv' (hm.dB.ptr (by omega))
    d.bc_bW d.bc_bB d.bW_bB (Ne.symm d.bc_g0) (Ne.symm d.bW_g0) (Ne.symm d.bB_g0)
    (Ne.symm d.bc_g4) (Ne.symm d.bW_g4) (Ne.symm d.bB_g4) (Hybrid.Footprint.AgreesB.refl _ _)
    cvc cvW cvB ?_
  intro le2 m2 ho2 hc2 hw2 hb2 hu2 hk2 hg2
  have hm2 : Mem m2 L ctx (initSt lab ptn active numcells) aw :=
    Mem.away hok hm (hu2.mono fun z h => by rcases h with h | h | h <;> simp [h]) (hk2 _) (hk2 _)
      ⟨_, hc2⟩
  have hn2 : PTree.get dense.id.n le2 = some (.Vint (ir n)) := by rw [ho2 _ (by decide)]; exact en
  -- posp = bucket + (n + 2)
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_pospE rfl find_naugraphBucket (hm2.dB.ptr (by omega)) hn2 (by omega)]
  simp only [seqPost, Post.after, E0_append]
  generalize hle2p : PTree.set dense.id.posp (.Vptr L.bB (pospOfs n)) le2 = le2p
  have hp2 : ∀ k, k ≠ dense.id.posp → k ≠ dense.id.i →
      PTree.get k le2p = PTree.get k (coreLoaded (n := n) L le) := fun k h1 h2 => by
    rw [← hle2p, temps_gso _ _ h1, ho2 _ h2]
  have hP := hm2.ptn
  refine wp_entryWalk (P := parOf n L) (fm := (RefineCore.init (parOf n L) sE).ptn)
    (c0 := (RefineCore.init (parOf n L) sE).count) (p0 := (RefineCore.init (parOf n L) sE).posp)
    hok hpsz hlast hpre.ptnSmall hN2 rfl rfl hptn
    (fun j hj => by
      simp only [RefineCore.init, RefineCells.upd, RefineCore.zeroBelow, parOf]
      by_cases h0 : j = 0
      · simp [h0]
      · simp [h0, hj])
    (fun j hj => by simp [RefineCore.init, RefineCore.zeroBelow, parOf, hj])
    (by rw [hp2 _ (by decide) (by decide)]; exact ec)
    (by rw [hp2 _ (by decide) (by decide)]; exact en)
    (by rw [hp2 _ (by decide) (by decide)]
        simp (config := {decide := true}) only [coreLoaded, temps_gso, temps_gss])
    (by rw [hp2 _ (by decide) (by decide)]
        simp (config := {decide := true}) only [coreLoaded, temps_gso, temps_gss])
    (by rw [← hle2p, temps_gss])
    hc2 hb2 hP hg2 cvc cvB ?_
  intro le3 m3 v3 cnt ho3 hv3 hvi3 hvc3 hlist3 hR hX3 hu3 hk3 hg3
  have hT3 : ∀ k, k ≠ dense.id.cell1 → k ≠ dense.id.cell2 → k ≠ dense.id.prev → k ≠ dense.id.posp →
      k ≠ dense.id.i → PTree.get k le3 = PTree.get k (coreLoaded (n := n) L le) :=
    fun k h1 h2 h3 h4 h5 => by rw [ho3 k h1 h2 h3, hp2 k h4 h5]
  have hm3 : Mem m3 L ctx (initSt lab ptn active numcells) aw :=
    Mem.away hok hm2 (hu3.mono fun z h => by rcases h with h | h <;> simp [h]) (hk3 _) (hk3 _)
      ⟨_, hv3⟩
  have hnc4 : Exec.evalExpr ge empty_env le3 m3 (.Ederef (pi dense.id.numcells) tint) =
      some (.Vint (ir numcells)) := by
    simp only [Exec.evalExpr, pi]
    rw [hT3 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) only [coreLoaded, temps_gso, temps_gss, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode]
    apply load_array hm3.nc (show 0 < 1 by decide)
    unfold elemOfs
    rw [show csize .Mint32 * ((0 : Nat) : Int) = 0 by simp, Int.add_zero, zOfInt_intOfZ]
  have hncl := hpre.ncLe
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [Exec.evalExpr, hnc4]
  simp only [typeof, cop, cast_int_long_ir (a := numcells) ⟨by omega, by omega⟩]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, typeof, cop]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  simp only [seqPost, Post.after, E0_append]
  wp_step
  -- the self-copy of `active` and `workset`
  have nS3 : ¬ (L.bS = L.bc ∨ L.bS = L.bW ∨ L.bS = L.bB) := by
    rintro (h | h | h)
    · exact d.bc_bS h.symm
    · exact d.bW_bS h.symm
    · exact d.bS_bB h
  have hu23 : Unch m m3 (fun z => z = L.bc ∨ z = L.bW ∨ z = L.bB) :=
    hu2.trans (hu3.mono fun z h => by rcases h with h | h <;> simp [h])
  have hs3 : ArrayAt m3 .Mint64 L.bS (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (longs wsv) L.M := by
    rw [u0]; exact ((arr_prefix hws0 hcS).unch hu23 nS3).congr fun _ _ => rfl
  refine wp_copyLoopCA hm3.act hs3 (by omega)
    (by simp (config := {decide := true}) only [temps_gso, temps_gss]
        rw [hT3 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [coreLoaded, temps_gso, temps_gss])
    (by simp (config := {decide := true}) only [temps_gso, temps_gss]
        rw [hT3 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [coreLoaded, temps_gso, temps_gss])
    (hm3.dS.ptr (by omega)) d.ba_bS (Ne.symm d.ba_g2) (Ne.symm d.bS_g2) hg3 cvA cvS ?_
  intro le5 m5 ho5 ha5 hs5 hpa5 hps5 hu5 hk5 hg5
  simp only [seqPost, Post.after, E0_append]
  -- frames
  let S5 : block → Prop := fun z => z = L.bc ∨ z = L.bW ∨ z = L.bB ∨ z = L.ba ∨ z = L.bS
  have huT : Unch m m5 S5 :=
    (hu23.mono fun z h => by rcases h with h | h | h <;> simp [S5, h]).trans
      (hu5.mono fun z h => by rcases h with h | h <;> simp [S5, h])
  have nS5 : ∀ {z : block}, z ≠ L.bc → z ≠ L.bW → z ≠ L.bB → z ≠ L.ba → z ≠ L.bS → ¬ S5 z :=
    fun h1 h2 h3 h4 h5 h => by rcases h with h | h | h | h | h <;> contradiction
  have hkT : Alloc.KeepA m m5 := hk2.trans (hk3.trans hk5)
  have hwr : Unch m m5 L.writes := huT.mono fun z h => by
    rcases h with h | h | h | h | h <;> simp [Loc.writes, h]
  have nR : ¬ S5 bR := nS5 (Ne.symm (show L.bc ≠ bR from hA 4 (by decide))) (Ne.symm (show L.bW ≠ bR from hA 7 (by decide)))
    (Ne.symm (show L.bB ≠ bR from hA 9 (by decide))) (Ne.symm (show L.ba ≠ bR from hA 5 (by decide)))
    (Ne.symm (show L.bS ≠ bR from hA 8 (by decide)))
  have nAS : ∀ {z : block}, z ≠ L.ba → z ≠ L.bS → ¬ (z = L.ba ∨ z = L.bS) :=
    fun h1 h2 h => by rcases h with h | h <;> contradiction
  have hv5 := hv3.unch hu5 (nAS d.bc_ba d.bc_bS)
  have hm5 : Mem m5 L ctx (initSt lab ptn active numcells) aw :=
    Mem.frame hok hm hwr (hkT _) (hkT _) (hkT _)
      (hm.lab.unch huT (nS5 d.bl_bc d.bl_bW d.bl_bB d.bl_ba d.bl_bS))
      (hm.ptn.unch huT (nS5 d.bp_bc d.bp_bW d.bp_bB d.bp_ba d.bp_bS))
      (hm.nc.unch huT (nS5 d.bn_bc d.bn_bW d.bn_bB d.bn_ba d.bn_bS)) ha5 hm.actRep ⟨_, hv5⟩
  obtain ⟨-, bw, hbw, hb0, hpo⟩ := hX3
  have hbw5 := hbw.unch hu5 (nAS d.ba_bB.symm d.bS_bB.symm)
  have hw5 := (hw2.unch hu3 (by rintro (h | h); exact d.bc_bW h.symm; exact d.bW_bB h)).unch hu5
    (nAS d.ba_bW.symm d.bW_bS)
  have hrb : ∀ a : Lib.Integers.int64, Int64.repr (zOfInt (bv64 a).toNat) = a :=
    fun a => bv64_inj.mp (RefineCells.bv64_toNat_repr _)
  -- the model's scan
  let P := parOf n L
  let s₀ := entrySt P sE ptn L.level cnt
  have hsp : CellList.SpliceInv (RefineCells.cvOf (RefineCore.init P sE).count) ptn L.level 0 n 0 0 := by
    show CellList.SpliceInv (RefineCells.cvOf (RefineCells.upd (RefineCore.zeroBelow sE.count n) 0 (n : Int)))
      ptn L.level 0 n 0 0
    rw [RefineCells.cvOf_upd]
    simpa using CellList.SpliceInv.init (RefineCells.cvOf (RefineCore.zeroBelow sE.count n)) ptn L.level 0 n
  obtain ⟨c', p', hsc, hl', hp'⟩ := RefineCore.scan_sim (P := P) (f := (RefineCore.init P sE).ptn)
    (level := L.level) rfl hpsz hlast hptn P.n 0 0 (RefineCore.init P sE).count
    (RefineCore.init P sE).posp (by omega) (Nat.zero_le _) hsp
    (fun c' h => absurd h (Nat.not_lt_zero _))
  have hsc' := hsc.symm.trans hR
  simp only [Option.some.injEq, Prod.mk.injEq] at hsc'
  obtain ⟨h1, h2⟩ := hsc'
  subst c' p'
  have hcorr : RefineCore.Corr L.M s₀ (initSt lab ptn active numcells) :=
    ⟨fun i hi => hlab i hi, fun i hi => hptn i hi,
      Graph.setRep_congr hm.actRep fun w hw => (hact w hw).symm,
      by simp [s₀, entrySt, RefineCore.init, initSt, hnc], by simp [s₀, entrySt, initSt],
      by simp [s₀, entrySt, initSt], by simp [s₀, entrySt, RefineCore.init, initSt, hnc]⟩
  have hposp5 : ArrayAt m5 .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n)))
      (fun i => .Vint (ir (s₀.posp i))) n := by
    rw [pospOfs_base hok.nlt]
    exact (hbw5.upper (k := n + 2) (n := n) (by omega)).congr fun j hj => hpo j hj
  have hgh : Ghost n L s₀ (initSt lab ptn active numcells) m5 :=
    { corr := hcorr
      act := ha5.congr fun k hk => by
        simp only [longs, s₀, entrySt, RefineCore.init]; rw [hact k hk, hrb]
      cnt := hv5.congr fun i hi => hvc3 i hi
      bkt := (arr_prefix hbw5 (by omega)).congr fun i hi => by
        rw [hb0 i hi]; simp [s₀, entrySt, RefineCore.init, RefineCore.zeroBelow, P, parOf, hi]
      wp := hw5.congr fun i hi => by
        simp [s₀, entrySt, RefineCore.init, RefineCore.zeroBelow, P, parOf, hi]
      posp := hposp5
      ws := (by rw [u0] at hs5; exact hs5 : ArrayAt m5 .Mint64 L.bS 0 (longs wsv) L.M).congr
        fun k hk => by
          simp only [longs, s₀, entrySt, RefineCore.init]; rw [hws k hk, hrb] }
  have hinv : RefineCore.Inv P L.level s₀ (initSt lab ptn active numcells) :=
    { corr := hcorr, list := hl', posp := hp', ok := hok0
      small := fun i hi => by have := hpre.ptnSmall i hi; simp only [initSt]; omega
      hint := by simp only [initSt]; omega
      maxpos := by simp only [initSt]; omega }
  have hxc : XC n L bR m5 (initSt lab ptn active numcells) :=
    { cnt := ⟨⟨v3, hv5, hvi3, hlist3⟩, ⟨_, hposp5, fun c hc hs => by
          obtain ⟨e, he, hie⟩ := hp' c hc hs
          exact ⟨e, by show val.Vint (ir (s₀.posp c)) = _; rw [show s₀.posp c = e from he], hie⟩⟩,
        hcB⟩
      bk := ⟨⟨_, hgh.bkt⟩, ⟨_, hgh.posp⟩⟩
      wp := ⟨_, hgh.wp⟩
      sT := (structOk_scratch hpre.scratch 30 11 (by decide) (by rw [oT_zero]; rfl)).unch huT nR
      sC := (structOk_scratch hpre.scratch 16 14 (by decide) (by rw [oC_zero]; rfl)).unch huT nR
      act := hpa5
      fields := hpre.fields.unch huT nR }
  have tm : ∀ z, z ≠ dense.id.i → z ≠ dense.id.maxpos → z ≠ dense.id.hint → z ≠ dense.id.split1 →
      z ≠ dense.id.longcode → z ≠ dense.id.cell1 → z ≠ dense.id.cell2 → z ≠ dense.id.prev →
      z ≠ dense.id.posp → PTree.get z le5 = PTree.get z (coreLoaded (n := n) L le) :=
    fun z h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
      rw [ho5 z h1, temps_gso _ _ h2, temps_gso _ _ h3, temps_gso _ _ h4, temps_gso _ _ h5,
        hT3 z h6 h7 h8 h9 h1]
  have htm : TmpC le5 L (initSt lab ptn active numcells) := by
    constructor <;>
      first
      | (rw [tm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)]
         simp (config := {decide := true}) only [coreLoaded, temps_gso, temps_gss])
      | (rw [ho5 _ (by decide)]
         simp (config := {decide := true}) only [temps_gso, temps_gss, initSt]; done)
      | (rw [ho5 _ (by decide)]
         simp (config := {decide := true}) only [temps_gso, temps_gss, initSt]; rfl)
  have hkr : KR bR le5 := by
    show PTree.get _ _ = _
    rw [tm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    simp (config := {decide := true}) only [coreLoaded, temps_gso]
    exact hr
  have hsi : StInv n L (initSt lab ptn active numcells) :=
    { ok := hok0, ptnSmall := hpre.ptnSmall
      ncSmall := by simp only [initSt]; omega
      hint := by simp only [initSt]; omega
      maxpos := by simp only [initSt]; omega
      code := by simp only [initSt]; omega }
  refine hQ le5 m5 cnt ?_ ⟨aw, hm5, htm, hkr, hsi⟩ hxc hgh hinv hg5 hps5
    (hwr.mono fun _ h => .inl h) hkT
  unfold RefineCore.entryLoop
  rw [hR]
  rfl

end NautyVerified.Proofs.Refine
