import Track4.Fn.Search.Othernode.LeafFull
import Track4.Fn.Search.Othernode.AutoFirst5

/-!
# `othernode0`: the canonical-labelling test at 115 against `classifyCanon`

* `ccan_bad`, `ccan_b0`, `ccan_721`: `classifyCanon` in each case the code distinguishes.
* `ocanon115`: from `OLeafAt` at 115 with `ecx = comp_canon` (any of -1, 0, 1): the return with
  `leafExit (classifyCanon …).1 level (classifyCanon …).2` and its emitted words. The
  `autoFirst` leaf falls through to it when `isautom` fails.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search Track4.IO
open Hex.GraphIso.Nauty (Search VSet Leaf)
open Track4.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

theorem ccan_bad (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (st : Search n)
    (hc : st.compCanon < 0) : NautyVerified.Spec.classifyCanon ctx level st = (.bad, st) := by
  have e : NautyVerified.Spec.canonTestS ctx level st = (st, 0) := by
    unfold NautyVerified.Spec.canonTestS; rw [if_neg (by omega)]
  unfold NautyVerified.Spec.classifyCanon
  rw [e]
  simp only [show ¬ st.compCanon = 0 by omega, show ¬ st.compCanon > 0 by omega, ↓reduceIte]

theorem ccan_b0 (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (st : Search n)
    (hc : 0 ≤ st.compCanon) (hc1 : st.compCanon ≤ 1) (hq : st.compCanon = 0 → level < st.canonlevel) :
    NautyVerified.Spec.classifyCanon ctx level st = (.better 0, ocanSt st) := by
  unfold NautyVerified.Spec.classifyCanon NautyVerified.Spec.canonTestS ocanSt
  by_cases h0 : st.compCanon = 0
  · simp only [h0, ↓reduceIte, hq h0]
    rfl
  · have hp : st.compCanon > 0 := by omega
    simp only [h0, hp, ↓reduceIte]

theorem ccan_721 (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (st : Search n)
    (h0 : st.compCanon = 0) (hq : st.canonlevel ≤ level) :
    NautyVerified.Spec.classifyCanon ctx level st =
      if (o721St ctx st).compCanon = 0 then
        (.autoCanon, Hex.GraphIso.Nauty.scatter (o721St ctx st).canonlab (o721St ctx st))
      else if (o721St ctx st).compCanon > 0 then (.better (o721Sr ctx st), o721St ctx st)
      else (.bad, o721St ctx st) := by
  unfold NautyVerified.Spec.classifyCanon
  rw [canonTestS_721 ctx level st h0 hq]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **115 against `classifyCanon`**. -/
theorem ocanon115 (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level : Nat) (O : List UInt8) (R : Mem 64 → Prop) (st : Search n)
    (b : OP → Int) (chain : List TcNode) (nd : TcNode) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hED : 288 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hl : level < 2 ^ 31) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hnc1 : 1 ≤ st.noncheaplevel) (hncl : st.noncheaplevel ≤ level) (hec : 0 ≤ st.eqlevCanon)
    (hgf : st.gcaFirst < level) (hgc : st.gcaCanon < level) (hci : st.cosetindex < n)
    (hcl : ∀ i < n, st.canonlab[i]! < n) (hcls : ∀ u < n, ∃ i < n, st.canonlab[i]! = u)
    (hA : OLeafAt E S ctx chain0 level (OutState os.out O ⋆ R) st b chain nd s)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 st.compCanon) (hT : Tabs s)
    (hk : ∀ (os' : OS) t, os'.stdin = os.stdin →
      SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.leafExit
          (NautyVerified.Spec.classifyCanon ctx level st).1 level
          (NautyVerified.Spec.classifyCanon ctx level st).2).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit
          (NautyVerified.Spec.classifyCanon ctx level st).1 level
          (NautyVerified.Spec.classifyCanon ctx level st).2).1).2 chain ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (gensWords
          (added (NautyVerified.Spec.classifyCanon ctx level st).2
            (Hex.GraphIso.Nauty.leafExit (NautyVerified.Spec.classifyCanon ctx level st).1 level
              (NautyVerified.Spec.classifyCanon ctx level st).2).2) n)) ⋆ R))) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level
        (Hex.GraphIso.Nauty.leafExit (NautyVerified.Spec.classifyCanon ctx level st).1 level
          (NautyVerified.Spec.classifyCanon ctx level st).2).1).1 →
      Tabs t → Eventually (Proc.step denseImage) G ⟨⟨t, E.ra⟩, os', none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 115⟩, os, none⟩ := by
  have hA0 := hA
  obtain ⟨hnd, hco, htk, hB, hsv, hrsp, hdf, hr14, hr13, hr15, hr12, hrbp, hrbx⟩ := hA
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := hrbx.trans hrdx
  have hsc : -1 ≤ st.compCanon ∧ st.compCanon ≤ 1 := by
    have hm : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆
        ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
    have := (NautyStatics.open hm).1.scalars
    omega
  have hr12' : s.regs.r12.toBitVec = S.lab := by rw [hr12]; exact hrdi
  have hrbp' : s.regs.rbp.toBitVec = S.ptn := by rw [hrbp]; exact hrsi
  have hr15' : s.regs.r15.toBitVec.setWidth 32 = 0#32 := by rw [hr15]; rfl
  by_cases hc : st.compCanon < 0
  · -- `comp_canon = -1`: 656, the bad leaf
    have e := ccan_bad ctx level st hc
    rw [e] at hk
    refine run019 (oseg_s0m E b s S ctx st false false chain _ hrsp hrcx hB) hT ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, hB1, hr1, hd1⟩ hT1
    simp only at hpc1 hB1 hr1 hd1 hT1
    subst hpc1
    rw [if_neg (by omega)]
    have hm1 : s1.dmem =⋆ NautyStatics S ctx st false false chain ⋆
        ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At (setF b .sr 0) ⋆ Outer E)) :=
      fp_conv (by ac_rfl) hB1
    refine run019 (oseg_s656n s1 S ctx st false chain _ level hln
      (by rw [hr1, hrcx, show st.compCanon = -1 by omega]) (by rw [hr1]; exact hrbx') hm1) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, hrsp2, hdf2, hrbx2, hrbp2, h122, -, -, h152⟩ hT2
    simp only at hpc2 hm2 hrsp2 hdf2 hrbx2 hrbp2 h122 h152 hT2
    subst hpc2
    obtain ⟨e1, e2⟩ := obadSt_eqs level st
    rw [leafExit_bad] at hk
    refine oprune_proc E S ctx (obadSt level st) chain level (setF b .sr 0) (Heap ⋆ (OutState os.out O ⋆ R)) s2 os G (by omega)
      hED' hal hl (by rw [e1]; exact hnc1) (by rw [e1]; exact hncl) (by rw [e2]; exact hec)
      (by unfold OBody; exact fp_conv (by ac_rfl) hm2) (hsv.set 0 (by decide)) (by rw [hrsp2, hr1]; exact hrsp)
      (by rw [hdf2, hd1, hdf]) (by rw [hrbx2, hr1]; exact hrbx') (by rw [h122, hr1]; exact hr12')
      (by rw [hrbp2, hr1]; exact hrbp') (by rw [h152, hr1]; exact hr15') hT2 ?_
    intro t hR hrax hTt
    have k := hk os t rfl
    rw [← leafExit_bad, oadded_nil' _ _ _ (by simp) (by simp), leafExit_bad] at k
    simp only [decimalLines, List.flatMap_nil, List.append_nil] at k
    exact k hR hrax hTt
  · refine ocanon_proc E S ctx st chain level b _ s os G (by omega) hED' hal hl hl1 hln hnc1 hncl
      (by omega) hB hsv hrsp hdf hrcx hrbx' hr12' hrbp' hr15' hT ?_ ?_
    · intro hq t hR hrax hTt
      have e := ccan_b0 ctx level st (by omega) hsc.2 hq
      rw [e] at hk
      have k := hk os t rfl
      rw [oadded_nil' _ _ _ (by simp) (by simp)] at k
      simp only [decimalLines, List.flatMap_nil, List.append_nil] at k
      exact k hR hrax hTt
    · intro h0 hq s' hB' hr9 hrsp' hdf' hrbx'' hrbp'' h12' h13' h14' h15' hT'
      have e := ccan_721 ctx level st h0 hq
      have hA' : OLeafAt E S ctx chain0 level (OutState os.out O ⋆ R) st (setF b .sr 0) chain nd s' :=
        ⟨hnd, hco, htk, hB', hsv.set 0 (by decide), by rw [hrsp']; exact hrsp, by rw [hdf']; exact hdf,
          by rw [h14']; exact hr14, by rw [h13']; exact hr13, by rw [h15']; exact hr15,
          by rw [h12']; exact hr12, by rw [hrbp'']; exact hrbp, by rw [hrbx'']; exact hrbx⟩
      refine o721_leaf E S ctx chain0 level _ st (setF b .sr 0) chain nd s' os G hED hED' hal hl hl1
        hln hrdi hrsi hrdx hnc1 hncl hec hcl hcls hA' hr9 hT' ?_ ?_ ?_
      · intro hneg t hR hrax hTt
        have e' : NautyVerified.Spec.classifyCanon ctx level st = (.bad, o721St ctx st) := by
          rw [e, if_neg (by omega), if_neg (by omega)]
        rw [e'] at hk
        have k := hk os t rfl
        rw [oadded_nil' _ _ _ (by simp) (by simp)] at k
        simp only [decimalLines, List.flatMap_nil, List.append_nil] at k
        exact k hR hrax hTt
      · intro hpos t hR hrax hTt
        have e' : NautyVerified.Spec.classifyCanon ctx level st =
            (.better (o721Sr ctx st), o721St ctx st) := by
          rw [e, if_neg (by omega), if_pos hpos]
        rw [e'] at hk
        have k := hk os t rfl
        rw [oadded_nil' _ _ _ (by simp) (by simp)] at k
        simp only [decimalLines, List.flatMap_nil, List.append_nil] at k
        exact k hR hrax hTt
      · intro hz s2 hA2 hT2
        have e' : NautyVerified.Spec.classifyCanon ctx level st =
            (.autoCanon, Hex.GraphIso.Nauty.scatter (o721St ctx st).canonlab (o721St ctx st)) := by
          rw [e, if_pos hz]
        rw [e'] at hk
        exact oauto_canon E S ctx chain0 level O R (o721St ctx st) _ chain nd s2 os G hED hED' hal
          hl hln hrdi hrdx hgf hgc hci hcl hcls hA2 hT2 hk

end C

end Track4.Search.Othernode
