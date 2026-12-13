import Track4.Sp.Fn.Search.Othernode.ChildK
import Track4.Sp.Fn.Search.Othernode.ChildL
import Track4.Sp.Fn.Search.Firstpath.After

/-!
# `othernode0`: after a child that did not unwind past the node (index 358 to 320 or 219)

* `orec_seg` (364 to 402): the rescan and the clamps, the statics becoming
  `recover nautyInf level st`.
* `orec_proc`: `OAtW` at 364 to `OAtW` at 402 with the recovered state.
* `oafter_proc` (358 to 402): the `needshortprune` test, `shortprune` when it is set, the
  `tv == tv1` test, `longprune` after the first child, then `recover`, in `otherChild`'s order.
* `onx_proc` (402 to 320 or 219): `nextelement(tcell, m, tv)`; the loop head with the new cursor,
  or the return block with `eax = level - 1` when the cell has no further element.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv clamp1 clamp2 clamp3 clamp4 clamps_recover statics_tcv TcV)
open Track4.SparseDispatch (NausparseAt)
open Hex.GraphIso.Nauty (VSet)

section R
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **`recover`** (index 364 to 402). -/
theorem orec_seg (s : MachineData) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (Y : Mem 64 → Prop) (level : Nat)
    (h1 : 1 ≤ level) (hl : level + 1 < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = S.ptn)
    (hr12 : s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (level + 1)))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 402 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (Hex.GraphIso.Nauty.recover nautyInf level st) pre nsp chain ⋆ Y)
      ⟨s, chunk019.toExecutable.addrOf 364⟩ := by
  refine eventually_trans _ _ _ _ (orec_loop s S ctx st pre nsp chain Y level h1 (by omega) hrbp hrbx hm)
    fun ⟨t1, pc1⟩ ⟨hpc, a1, a2, a3, a4, a5, a6, a7, a8, am⟩ => ?_
  simp only at hpc a1 a2 a3 a4 a5 a6 a7 a8 am
  subst hpc
  refine eventually_trans _ _ _ _ (ocl1 t1 S ctx _ pre nsp chain Y level hl
    (by rw [a5]; exact hr12) (by rw [a3]; exact hrbx) am)
    fun ⟨t2, pc2⟩ ⟨hpc, b1, b2, b3, b4, b5, b6, b7, b8, bm⟩ => ?_
  simp only at hpc b1 b2 b3 b4 b5 b6 b7 b8 bm
  subst hpc
  refine eventually_trans _ _ _ _ (ocl2 t2 S ctx _ pre nsp chain Y level hl
    (by rw [b3, a3]; exact hrbx) bm)
    fun ⟨t3, pc3⟩ ⟨hpc, c1, c2, c3, c4, c5, c6, c7, c8, cm⟩ => ?_
  simp only at hpc c1 c2 c3 c4 c5 c6 c7 c8 cm
  subst hpc
  refine eventually_trans _ _ _ _ (ocl3 t3 S ctx _ pre nsp chain Y cm)
    fun ⟨t4, pc4⟩ ⟨hpc, d1, d2, d3, d4, d5, d6, d7, d8, dm⟩ => ?_
  simp only at hpc d1 d2 d3 d4 d5 d6 d7 d8 dm
  subst hpc
  refine eventually_trans _ _ _ _ (ocl4 t4 S ctx
    (clamp2 level (clamp1 level (Track4SpSweep.reopenK level n st))) pre nsp chain Y level hl
    (by rw [d3, c3, b3, a3]; exact hrbx) (by rw [dm]; exact cm))
    fun ⟨t5, pc5⟩ ⟨hpc, e1, e2, e3, e4, e5, e6, e7, e8, em⟩ => ?_
  simp only at hpc e1 e2 e3 e4 e5 e6 e7 e8 em
  subst hpc
  refine eventually_weaken _ _ _ _ (fun ⟨t6, pc6⟩ ⟨hpc, f1, f2, f3, f4, f5, f6, f7, f8, fm⟩ => ?_)
    (ocl5 t5 S ctx (clamp3 level (clamp2 level (clamp1 level (Track4SpSweep.reopenK level n st))))
      pre nsp chain Y level hl (by rw [e3, d3, c3, b3, a3]; exact hrbx) em)
  simp only at hpc f1 f2 f3 f4 f5 f6 f7 f8 fm
  rw [clamps_recover] at fm
  exact ⟨hpc, by rw [f1, e1, d1, c1, b1, a1], by rw [f2, e2, d2, c2, b2, a2],
    by rw [f3, e3, d3, c3, b3, a3], by rw [f4, e4, d4, c4, b4, a4], by rw [f5, e5, d5, c5, b5, a5],
    by rw [f6, e6, d6, c6, b6, a6], by rw [f7, e7, d7, c7, b7, a7], by rw [f8, e8, d8, c8, b8, a8],
    fm⟩

end R

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **`recover` in the process** (index 364 to 402). -/
theorem orec_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) (os : OS) (G : Proc → Prop)
    (h1 : 1 ≤ level) (hl : level + 1 < 2 ^ 31)
    (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hA : OAtW E S ctx false chain0 level nc Z tc tv1 cl st false tv s) (hT : Tabs s)
    (hk : ∀ s1, OAtW E S ctx false chain0 level nc Z tc tv1 cl
        (Track4SpSweep.recoverP nautyInf level st) false tv s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G ⟨⟨s1, chunk019.toExecutable.addrOf 402⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 364⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2,
    htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hA
  have hm0 : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
  refine run019 (orec_seg s S ctx st false false chain _ level h1 hl (by rw [hrbp]; exact hptn) hr12
    (by rw [hrbx]; exact hrdx) hm0) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, g1, g2, g3, g4, g5, g6, g7, g8, gm⟩ hT1
  simp only at hpc g1 g2 g3 g4 g5 g6 g7 g8 gm hT1
  subst hpc
  have hB1 : OBody E b (NautyStatics S ctx (Track4SpSweep.recoverP nautyInf level st) false false
      chain ⋆ (Heap ⋆ Z)) t1 :=
    show t1.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _) by
      rw [← Track4SpSweep.NautyStatics_recoverP]; exact fp_conv (by ac_rfl) gm
  exact hk t1 ⟨b, chain, nd, tw, hnd, hok, htake, hB1, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2,
    htc0, htcn, by rw [g1]; exact hrsp, by rw [g2]; exact hdf, by rw [g6]; exact hr13,
    by rw [g7]; exact hr14, by rw [g4]; exact hrbp, by rw [g3]; exact hrbx,
    by rw [g5]; exact hr12, by rw [g8]; exact hr15⟩ hT1

/-- The cell after a child, in `otherChild`'s order: `shortprune` on request, then `longprune`
after the first child. -/
abbrev oprunedCell {n : Nat} (cl : VSet n) (st : Search n) (nsp : Bool) (tv tv1 : Nat) : VSet n :=
  if tv == tv1 then
    Hex.GraphIso.Nauty.longprune (if nsp then Hex.GraphIso.Nauty.shortprune cl st else cl)
      st.fixedpts st.autos
  else if nsp then Hex.GraphIso.Nauty.shortprune cl st else cl

set_option maxHeartbeats 8000000 in
/-- **From the `needshortprune` test to the step** (index 358 to 402). -/
theorem oafter_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (nsp : Bool) (tv : Nat) (s : MachineData) (os : OS)
    (G : Proc → Prop)
    (hED : 224 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (h1 : 1 ≤ level) (hl : level + 1 < 2 ^ 31) (htv : tv < n) (htv1 : tv1 < n)
    (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hK : nsp = true → 0 < st.autos.size)
    (hA : OAtW E S ctx false chain0 level nc Z tc tv1 cl st nsp tv s) (hT : Tabs s)
    (hk : ∀ s1, OAtW E S ctx false chain0 level nc Z tc tv1 (oprunedCell cl st nsp tv tv1)
        (Track4SpSweep.recoverP nautyInf level st) false tv s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G ⟨⟨s1, chunk019.toExecutable.addrOf 402⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 358⟩, os, none⟩ := by
  have hSn : S.Ok n := by
    obtain ⟨b, chain, -, -, -, -, -, hB, -⟩ := hA
    have h : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆
        (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hnl := hSn.nlt
  -- the `tv == tv1` test and what follows, from a state with `needshortprune = 0`
  have tail : ∀ (cl' : VSet n) (k : Nat) (t : MachineData),
      OAtW E S ctx false chain0 level nc Z tc tv1 cl' st false tv t →
      t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M → Tabs t →
      k = (if tv = tv1 then 424 else 364) →
      (∀ s1, OAtW E S ctx false chain0 level nc Z tc tv1
        (if tv == tv1 then Hex.GraphIso.Nauty.longprune cl' st.fixedpts st.autos else cl')
        (Track4SpSweep.recoverP nautyInf level st) false tv s1 → Tabs s1 →
        Eventually (Proc.step sparseImage) G ⟨⟨s1, chunk019.toExecutable.addrOf 402⟩, os, none⟩) →
      Eventually (Proc.step sparseImage) G ⟨⟨t, chunk019.toExecutable.addrOf k⟩, os, none⟩ := by
    intro cl' k t hW hr8 hTt hkk hk'
    subst hkk
    by_cases he : tv = tv1
    · rw [if_pos he]
      simp only [he, beq_self_eq_true, ite_true] at hk'
      subst he
      exact olp_proc E S ctx chain0 level nc Z tc tv cl' st tv t os G hED hED' hal hW hr8 hTt
        fun s1 hW1 hT1 => orec_proc E S ctx chain0 level nc Z tc tv _ st tv s1 os G h1 hl hptn hrdx
          hW1 hT1 hk'
    · rw [if_neg he]
      have hb : (tv == tv1) = false := by simp [he]
      simp only [hb, Bool.false_eq_true, ite_false] at hk'
      exact orec_proc E S ctx chain0 level nc Z tc tv1 cl' st tv t os G h1 hl hptn hrdx hW hTt hk'
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2,
    htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hA
  obtain ⟨w8, hw8⟩ := hv08
  have hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆
      (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
  refine run019 (oseg_nsp s S ctx st false nsp chain _ hm) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, g1, g2, g3, g4, g5, g6, g7, g8, g9, gm⟩ hT1
  simp only at hpc g1 g2 g3 g4 g5 g6 g7 g8 g9 gm hT1
  subst hpc
  have hB1 : OBody E b (NautyStatics S ctx st false nsp chain ⋆ (Heap ⋆ Z)) t1 := by
    unfold OBody; rw [gm]; exact hB
  have hW1 : OAtW E S ctx false chain0 level nc Z tc tv1 cl st nsp tv t1 :=
    ⟨b, chain, nd, tw, hnd, hok, htake, hB1, hsv, hbnc, hbret, hbtc, hbtt, ⟨w8, hw8⟩, hrep, hnd2,
      htc0, htcn, by rw [g1]; exact hrsp, by rw [g2]; exact hdf, by rw [g7]; exact hr13,
      by rw [g8]; exact hr14, by rw [g5]; exact hrbp, by rw [g4]; exact hrbx,
      by rw [g6]; exact hr12, by rw [g9]; exact hr15⟩
  cases nsp with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, ⟨w8, hw8⟩, hrep,
      hnd2, htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hW1
    refine run019 (oseg_tv361 E b t1 S ctx st false false chain _ tv tv1 w8 (by omega) (by omega)
      hrsp hw8 hr15 hB) hT1 ?_
    rintro ⟨t2, pc2⟩ ⟨hpc, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, hdm⟩ hT2
    simp only at hpc h1' h2 h3 h4 h5 h6 h7 h8 h9 h10 hdm hT2
    subst hpc
    have hB2 : OBody E b (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) t2 := by
      unfold OBody; rw [hdm]; exact hB
    exact tail cl _ t2 ⟨b, chain, nd, tw, hnd, hok, htake, hB2, hsv, hbnc, hbret, hbtc, hbtt,
      ⟨w8, hw8⟩, hrep, hnd2, htc0, htcn, by rw [h1']; exact hrsp, by rw [h2]; exact hdf,
      by rw [h7]; exact hr13, by rw [h8]; exact hr14, by rw [h5]; exact hrbp, by rw [h4]; exact hrbx,
      by rw [h6]; exact hr12, by rw [h9]; exact hr15⟩ h10 hT2 rfl hk
  | true =>
    simp only [ite_true]
    have e : Hex.GraphIso.Nauty.shortprune cl st = cl.inter st.autos[st.autos.size - 1]!.2 :=
      Track4SpSweep.shortprune_last (hK rfl)
    simp only [oprunedCell, ite_true, e] at hk
    refine osp_proc E S ctx chain0 level nc Z tc tv1 cl st tv t1 os G (by omega) hED' hal (hK rfl)
      hW1 hT1 ?_
    intro s2 hW2 hT2
    obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, ⟨w8, hw8⟩, hrep,
      hnd2, htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hW2
    refine run019 (oseg_tv421 E b s2 S ctx st false false chain _ tv tv1 w8 (by omega) (by omega)
      hrsp hw8 hr15 hB) hT2 ?_
    rintro ⟨t2, pc2⟩ ⟨hpc, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, hdm⟩ hT3
    simp only at hpc h1' h2 h3 h4 h5 h6 h7 h8 h9 h10 hdm hT3
    subst hpc
    have hB2 : OBody E b (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) t2 := by
      unfold OBody; rw [hdm]; exact hB
    exact tail _ _ t2 ⟨b, chain, nd, tw, hnd, hok, htake, hB2, hsv, hbnc, hbret, hbtc, hbtt,
      ⟨w8, hw8⟩, hrep, hnd2, htc0, htcn, by rw [h1']; exact hrsp, by rw [h2]; exact hdf,
      by rw [h7]; exact hr13, by rw [h8]; exact hr14, by rw [h5]; exact hrbp, by rw [h4]; exact hrbx,
      by rw [h6]; exact hr12, by rw [h9]; exact hr15⟩ h10 hT3 rfl hk

set_option maxHeartbeats 4000000 in
/-- **The step to the next vertex** (index 402 to 320 or 219). -/
theorem onx_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8) (htv : tv < n)
    (hA : OAtW E S ctx false chain0 level nc Z tc tv1 cl st false tv s) (hT : Tabs s)
    (hnext : ∀ v s1, cl.nextElem (some tv) = some v →
      OAtL E S ctx false chain0 level nc Z tc tv1 cl st v s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G ⟨⟨s1, chunk019.toExecutable.addrOf 320⟩, os, none⟩)
    (hexit : cl.nextElem (some tv) = none → ∀ (chain : List TcNode) (t : MachineData),
      level ≤ chain.length → ChainOk S.M chain → chain.take (level - 1) = chain0.take (level - 1) →
      SysV.Ret E.D (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1) → Tabs t →
      Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 402⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2,
    htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hA
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆
        (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hnl := hS.nlt
  have hlen : level ≤ chain.length := by
    have := (List.getElem?_eq_some_iff.1 hnd).1; omega
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run019 (oseg_nx E b s S ctx st false false chain (Heap ⋆ Z) hED hED' hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrbx1, hrbp1, h121, h131, h141, h151,
    hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step sparseImage) G (⟨⟨t1, onret1 + 12476⟩, os, none⟩ : Proc)
  rw [onret1_target]
  obtain ⟨-, hOk2, Q, hQ, -⟩ := statics_tcv (R := RetCell onret1 (E.a - BitVec.ofNat 64 8) ⋆
    ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))) (fp_conv (by ac_rfl) hm1) hnd
  have hMl := hOk2.Mlt
  have hM1 := hOk2.M1
  have hnM := hOk2.nM
  have hF : t1.dmem =⋆ RetCell onret1 t1.regs.rsp.toBitVec ⋆ (Reserve 0 t1.regs.rsp.toBitVec ⋆
      (Fn.WordsAt nd.2.1 tw S.M ⋆
        ((SgAt S.g S.gl ctx ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
          (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ NausparseAt S.capD (ptr S.ws)))) ⋆
          (Q ⋆ ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z))))))) := by
    rw [hrsp1, Reserve, Owned.zero, emp_sep, wordsAt_eq, ← hnd2]
    exact fp_conv (by unfold TcV; ac_rfl) hQ
  have hdx : t1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (tv : Int) := by
    rw [hrdx1, hr15, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_nextelement_spec tw S.M (tv : Int) nd.2.1 _ _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, by rw [hrdi1]; exact hr13, hrsi1, hdx, hM1, by omega,
      by omega, by omega⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, -⟩, hnx, hdm2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  have hB2 : OBody E b (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _)
    rw [obody_call E 0 0 (by omega) hED', show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero,
      Owned.zero, emp_sep, emp_sep, hdm2]
    exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) hm1
  have e := Track4.Fn.RefineP.pk_nextElem (Track4.Fn.RefineP.pk_hrep hrep) hrep.1 (pos := some tv) hnx
  refine run019 (oseg_nx1 s2 _ rfl) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hrsp3, hdf3, hdm3, hrbx3, hrbp3, h123, h133, h143, h153⟩ hT3
  simp only at hpc3 hrsp3 hdf3 hdm3 hrbx3 hrbp3 h123 h133 h143 h153 hT3
  subst hpc3
  have hB3 : OBody E b (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) t3 := by
    unfold OBody; rw [hdm3]; exact hB2
  generalize hr : s2.regs.rax.toBitVec.setWidth 32 = r at e h153 hnx
  cases hc : cl.nextElem (some tv) with
  | none =>
    rw [hc] at e
    have hr1 : r.toInt = -1 := by
      by_cases h : r.toInt = -1
      · exact h
      · rw [if_neg h] at e; cases e
    have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr1]; decide)
    subst hr'
    simp only [show (BitVec.ofInt 32 (-1)).msb = true by decide, ite_true]
    refine run019 (oseg_ret E b _ t3 (by omega) hED' (by rw [hrsp3, hrsp2, hrsp1]; bv_omega)
      (by rw [hdf3, hdf2]) hB3 hsv) hT3 ?_
    rintro ⟨t, pct⟩ ⟨hpct, hret', hraxt⟩ hTt
    simp only at hpct hret' hraxt hTt
    subst hpct
    exact hexit hc chain t hlen hok htake hret' (by rw [hraxt]; exact hbret) hTt
  | some v =>
    rw [hc] at e
    have hv := Hex.GraphIso.Nauty.VSet.mem_lt (Hex.GraphIso.Nauty.VSet.nextElem_some hc).1
    have hr1 : r.toInt ≠ -1 := fun h => by rw [if_pos h] at e; cases e
    rw [if_neg hr1] at e
    have hv' : r.toInt.toNat = v := (Option.some.inj e).symm
    have h0 : 0 ≤ r.toInt := by
      rcases hnx with ⟨h, -⟩ | ⟨w, hw, -⟩
      · exact absurd h hr1
      · rw [hw]; omega
    have hrv : r = BitVec.ofInt 32 (v : Int) :=
      BitVec.eq_of_toInt_eq (by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega)
    subst hrv
    have hmsb : (BitVec.ofInt 32 (v : Int)).msb = false := by
      rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      simp only [decide_eq_false_iff_not, Int.not_lt]; omega
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte]
    exact hnext v t3 hc ⟨b, chain, nd, tw, hnd, hok, htake, hB3, hsv, hbnc, hbret, hbtc, hbtt, hv08,
      hrep, hnd2, htc0, htcn, by rw [hrsp3, hrsp2, hrsp1]; bv_omega, by rw [hdf3, hdf2],
      by rw [h133, s13, h131]; exact hr13, by rw [h143, s14, h141]; exact hr14,
      by rw [hrbp3, sbp, hrbp1]; exact hrbp, by rw [hrbx3, sbx, hrbx1]; exact hrbx,
      by rw [h123, s12, h121]; exact hr12, h153⟩ hT3

end P

end Track4.Sp.Search.Othernode
