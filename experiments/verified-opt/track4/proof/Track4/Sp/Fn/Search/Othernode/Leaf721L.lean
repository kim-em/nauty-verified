import Track4.Sp.Fn.Search.Othernode.Leaf721P

/-!
# `othernode0`: the `updatecan`/`testcanlab` leaf (721) in the process

`o721_leaf`: from `OLeafAt` at 721 (`comp_canon = 0`, `canonlevel ≤ level`, `numcells = n`):
`o721_proc`, then by `testcanlab`'s result
* `1`: 656 (`oseg_s656`) to the better leaf (`obetter_proc`, `sr = o721Sr`);
* `-1`: 656 (`oseg_s656n`) to the bad leaf's prune tail (`oprune_proc`, `leafExit_bad`);
* `0`: 740 (`autoCanon`, `hka`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv)
open Hex.GraphIso.Nauty (VSet)

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **The `updatecan`/`testcanlab` leaf at 721 in the process.** -/
theorem o721_leaf {UA : Prop} {dR : Nat} (hDB : Dispatch.DispatchBundle UA dR dR)
    (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level : Nat) (Z : Mem 64 → Prop) (st : Search n) (b : OP → Int)
    (chain : List TcNode) (nd : TcNode) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 328 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hl : level < 2 ^ 31) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hnc1 : 1 ≤ st.noncheaplevel) (hncl : st.noncheaplevel ≤ level) (hec : 0 ≤ st.eqlevCanon)
    (hcl : ∀ i < n, st.canonlab[i]! < n) (hcls : ∀ u < n, ∃ i < n, st.canonlab[i]! = u)
    (hfit : Fits ctx st.canong.toRows st.canonlab st.samerows)
    (hA : OLeafAt E S ctx chain0 level Z st b chain nd s)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hT : Tabs s)
    (hkbad : (o721St ctx st).compCanon < 0 → ∀ t, SysV.Ret E.D (NautyStatics S ctx
        (Hex.GraphIso.Nauty.leafExit .bad level (o721St ctx st)).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit .bad level (o721St ctx st)).1).2 chain ⋆
          (Heap ⋆ Z)) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32
        (exitValue level (Hex.GraphIso.Nauty.leafExit .bad level (o721St ctx st)).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩)
    (hkb : 0 < (o721St ctx st).compCanon → ∀ t, SysV.Ret E.D (NautyStatics S ctx
        (Hex.GraphIso.Nauty.leafExit (.better (o721Sr ctx st)) level (o721St ctx st)).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit (.better (o721Sr ctx st)) level
          (o721St ctx st)).1).2 chain ⋆ (Heap ⋆ Z)) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32
        (exitValue level (Hex.GraphIso.Nauty.leafExit (.better (o721Sr ctx st)) level
          (o721St ctx st)).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩)
    (hka : (o721St ctx st).compCanon = 0 → ∀ s',
      OLeafAt E S ctx chain0 level Z (o721St ctx st) (setF b .sr (o721Sr ctx st)) chain nd s' →
      Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 740⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 721⟩, os, none⟩ := by
  obtain ⟨hnd, hco, htk, hB, hsv, hrsp, hdf, hr14, hr13, hr15, hr12, hrbp, hrbx⟩ := hA
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := hrbx.trans hrdx
  have hr12' : s.regs.r12.toBitVec = S.lab := by rw [hr12]; exact hrdi
  have hrbp' : s.regs.rbp.toBitVec = S.ptn := by rw [hrbp]; exact hrsi
  have hr15' : s.regs.r15.toBitVec.setWidth 32 = 0#32 := by rw [hr15]; rfl
  refine o721_proc hDB E S ctx st chain b Z s os G hED hED' hal hcl hcls hfit hB hrsp hdf hr9 hr12' hT ?_
  intro s1 hB1 hrcx1 hrsp1 hdf1 f3 f4 f5 f6 f7 f8 hT1
  have hsv1 : OSaved E (setF b .sr (o721Sr ctx st)) := hsv.set _ (by decide)
  have hsr1 : (setF b .sr (o721Sr ctx st)) .sr = ((o721Sr ctx st : Nat) : Int) := setF_self _ _ _
  have hm1 : s1.dmem =⋆ NautyStatics S ctx (o721St ctx st) false false chain ⋆
      ((Heap ⋆ Z) ⋆ ((oframeR E.a).At (setF b .sr (o721Sr ctx st)) ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hB1
  obtain ⟨r1, r2, -⟩ := otestcanlab_range ctx (o721U ctx st).canong
    (o721U ctx st).lab
  have hc : (o721St ctx st).compCanon =
      (Track4.Sp.Hx.testcanlab ctx (o721U ctx st).canong (o721U ctx st).lab).1 := rfl
  by_cases h0 : (o721St ctx st).compCanon = 0
  · rw [if_pos h0]
    exact hka h0 s1 ⟨hnd, hco, htk, hB1, hsv1, hrsp1, hdf1, by rw [f7]; exact hr14,
      by rw [f6]; exact hr13, by rw [f8]; exact hr15, by rw [f5]; exact hr12,
      by rw [f4]; exact hrbp, by rw [f3]; exact hrbx⟩ hT1
  rw [if_neg h0]
  by_cases hp : 0 < (o721St ctx st).compCanon
  · have h1 : (o721St ctx st).compCanon = 1 := by omega
    refine run019 (oseg_s656 s1 S ctx (o721St ctx st) false chain _
      (by rw [hrcx1, h1]; rfl) hm1) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, hrdx2, hr92, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ hT2
    simp only at hpc2 hm2 hrdx2 hr92 g1 g2 g3 g4 g5 g6 g7 g8 g9 hT2
    subst hpc2
    exact obetter_proc E S ctx (o721St ctx st) chain level (o721Sr ctx st)
      (setF b .sr (o721Sr ctx st)) (Heap ⋆ Z) s2 os G (by omega) hED' hal hl hl1 hln hsr1
      (o721Sr_le ctx st) hnc1 hncl (by rw [OBody, hm2]; exact hB1) hsv1
      (by rw [g1]; exact hrsp1) (by rw [g2, hdf1]) (by rw [g4, f3]; exact hrbx') hrdx2 hr92
      (by rw [g6, f5]; exact hr12') (by rw [g5, f4]; exact hrbp') (by rw [g9, f8]; exact hr15')
      hT2 (hkb hp)
  · have hn1 : (o721St ctx st).compCanon = -1 := by omega
    refine run019 (oseg_s656n s1 S ctx (o721St ctx st) false chain _ level hln
      (by rw [hrcx1, hn1]) (by rw [f3]; exact hrbx') hm1) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, g1, g2, g3, g4, g5, g6, g7, g8⟩ hT2
    simp only at hpc2 hm2 g1 g2 g3 g4 g5 g6 g7 g8 hT2
    subst hpc2
    obtain ⟨e1, e2⟩ := obadSt_eqs level (o721St ctx st)
    have hk' := hkbad (by omega)
    rw [leafExit_bad] at hk'
    exact oprune_proc E S ctx (obadSt level (o721St ctx st)) chain level
      (setF b .sr (o721Sr ctx st)) (Heap ⋆ Z) s2 os G (by omega) hED' hal hl
      (by rw [e1]; exact hnc1) (by rw [e1]; exact hncl) (by rw [e2]; exact hec)
      (fp_conv (by ac_rfl) hm2) hsv1 (by rw [g1]; exact hrsp1) (by rw [g2, hdf1])
      (by rw [g3, f3]; exact hrbx') (by rw [g5, f5]; exact hr12') (by rw [g4, f4]; exact hrbp')
      (by rw [g8, f8]; exact hr15') hT2 hk'

end C

end Track4.Sp.Search.Othernode
