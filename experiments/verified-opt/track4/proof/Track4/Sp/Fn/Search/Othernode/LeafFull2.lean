import Track4.Sp.Fn.Search.Othernode.LeafFullA
import Track4.Sp.Fn.Search.Othernode.AutoProcI
import Track4.Sp.Fn.Search.Othernode.AutoProcJ
import Track4.Sp.Fn.Search.Othernode.AutoProcK
import Track4.Sp.Fn.Search.Othernode.AutoProcL
import Track4.Sp.Fn.Search.Othernode.AutoProcM
import Track4.Sp.Fn.Search.Othernode.AutoFirst
import Track4.Sp.Fn.Search.Othernode.AutoFirstR

/-!
# `othernode0`: the leaf side at 442 (`eqlev_first = level`), `OLeafFirst`

* `oleafExit_first`, `oadded_first`: the `autoFirst` leaf's model.
* `oauto_first`: the `autoFirst` leaf from 468 (after the `maxlevel` update) to the return.
* `oleaf_first_full : OLeafFirst`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search Track4.Sp.IO
open Hex.GraphIso.Nauty (VSet Leaf)
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

theorem oleafExit_first (level : Nat) (st : Search n) (hw : st.wsCap = 500)
    (hs : st.autos.size ≤ 500) :
    Hex.GraphIso.Nauty.leafExit .autoFirst level st =
      (.unwind (oadmSt (omaxSt level st)).gcaFirst false, ogenSt (oadmSt (omaxSt level st))) := by
  obtain ⟨-, -, -, -, ha, hc, -⟩ := omaxSt_fields level st
  have e0 : Hex.GraphIso.Nauty.leafExit .autoFirst level st =
      lxBody .autoFirst level (omaxSt level st) := by
    rw [leafExit_eq]
    unfold omaxSt
    by_cases h : level > st.maxlevel
    · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, h⟩), if_pos h]
    · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h' => h h'.2),
        if_neg h]
  rw [e0]
  simp only [lxBody]
  rw [oadmit_eq _ (by rw [hc]; exact hw) (by rw [ha]; exact hs)]

theorem oadded_first (τ : Search n) (level : Nat) :
    added τ (ogenSt (oadmSt (omaxSt level τ))) = [(oadmSt (omaxSt level τ)).workperm] := by
  have := (omaxSt_fields level τ).1
  simp only [added, ogenSt, oadmSt, ofmSt, this]; simp

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **The `autoFirst` leaf** from 468 (`maxlevel` updated) to the return. -/
theorem oauto_first (E : Env) (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain : List TcNode) (level : Nat) (O : List UInt8) (R : Mem 64 → Prop) (τ : Search n)
    (b : OP → Int) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 288 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hl : level < 2 ^ 31) (hgf : τ.gcaFirst < level)
    (hpi : ∀ x y, x < n → y < n → τ.workperm[x]! = τ.workperm[y]! → x = y)
    (hB : OBody E b (OSW S ctx (omaxSt level τ) false chain ⋆ (Heap ⋆ (OutState os.out O ⋆ R))) s)
    (hsv : OSaved E b) (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.pWP)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hT : Tabs s)
    (hk : ∀ (os' : OS) t, os'.stdin = os.stdin →
      SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.leafExit .autoFirst level τ).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit .autoFirst level τ).1).2 chain ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (gensWords
          (added τ (Hex.GraphIso.Nauty.leafExit .autoFirst level τ).2) n)) ⋆ R))) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level
        (Hex.GraphIso.Nauty.leafExit .autoFirst level τ).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 468⟩, os, none⟩ := by
  have hm : s.dmem =⋆ OSW S ctx (omaxSt level τ) false chain ⋆
      ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
  have hsi := (osw_iff.1 hm).1
  obtain ⟨-, e2, -, -, ha, hc, hw⟩ := omaxSt_fields level τ
  have hsz : (omaxSt level τ).autos.size ≤ 500 := by
    obtain ⟨-, -, fr, h⟩ := osw_iff.1 hm
    exact oav_autos_size h
  have hle := oleafExit_first level τ (by rw [← hc]; exact hsi.wsCap) (by rw [← ha]; exact hsz)
  rw [hle] at hk
  refine oblk_first E S ctx (omaxSt level τ) false chain b _ s os G hal (by omega) hED'
    (by rw [hw]; exact hpi) hB hrsp hdf hrdi hrcx hr8 hT ?_
  intro s1 hB1 hrsp1 hdf1 hrdi1 hrsi1 hrdx1 hr151 hrbx1 hrbp1 h121 h131 h141 hT1
  refine otail_first E S ctx (omaxSt level τ) chain b O R level s1 os G hal (by omega) hED' hl
    (by rw [e2]; exact hgf) hB1 hsv hrsp1 hdf1 hrdi1 hrsi1 hrdx1 hr151
    (by rw [hrbx1]; exact hrbx) hT1 ?_
  intro os' t hst hR hrax hTt
  have k := hk os' t hst
  rw [oadded_first] at k
  simp only [gensWords, List.flatMap_cons, List.flatMap_nil, List.append_nil] at k
  exact k hR hrax hTt

set_option maxHeartbeats 16000000 in
/-- **The leaf side at 442** (`eqlev_first = level`): L15's `oleaf_first_full`. -/
theorem oleaf_first_full {UA : Prop} {dR : Nat} : OLeafFirst UA dR := by
  intro hDB E n S ctx chain0 level nc code O R ct s os G hED hED' hal hl hl1 hln hnc hrdi hrsi hrdx
    hnc1 hncl hec hgf hgc hci hfl hfls hcl hcls hfit hef hA hT hkint hK
  have hA0 := hA
  obtain ⟨b, chain, nd, hnd, hcok, htake, hB, hsv, -, -, -, -, -, -, -, hrsp, hdf, hr14, hr13,
    hr15, hr12, hrbp, hrbx, hr8⟩ := hA
  have hm : s.dmem =⋆ NautyStatics S ctx ct.2.2.2 false false chain ⋆
      ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hB
  obtain ⟨hsi, hok, fr, hm0⟩ := NautyStatics.open hm
  have hn1 : 1 ≤ n := hok.n0
  have hnl := hok.nlt
  have hMl := hok.Mlt
  refine run019 (oseg_a442 s (bssOf S n ct.2.2.2 false (chainHead chain) fr) _ n nc (by omega) (by omega) rfl hr8 hm0) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hreg1, hd1, hdf1⟩ hT1
  simp only at hpc1 hreg1 hd1 hdf1 hT1
  subst hpc1
  by_cases hnn' : nc ≠ n
  · rw [if_neg hnn']
    have hci' : (Track4.Sp.Hx.classify ctx level nc ct.2.2.2).1 = .internal := by
      rw [oclassify_eq, if_neg (fun h => h.1 hef), if_pos hnn']
    exact hkint hci' t1 (hA0.congr hd1 (by rw [hreg1]) hdf1 (by rw [hreg1]) (by rw [hreg1])
      (by rw [hreg1]) (by rw [hreg1]) (by rw [hreg1]) (by rw [hreg1]) (by rw [hreg1])) hT1
  have hnn : nc = n := by omega
  rw [if_pos hnn]
  -- the scatter `workperm[firstlab[i]] := lab[i]`
  have hm1 : t1.dmem =⋆ NautyStatics S ctx ct.2.2.2 false false chain ⋆
      ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by rw [hd1]; exact hm
  refine oscat_first S ctx ct.2.2.2 false chain _ t1 os G hn1 hfl hfls
    (by rw [hreg1, hr8, hnn]) hm1 (by rw [hreg1, hr12]; exact hrdi) hT1 ?_
  intro s1 hms1 hrsp1 hdf1' hrbx1 hrbp1 h121 h131 h141 h151 hrdi1 hr81 hT1'
  -- `τ`'s facts
  have hτw : (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).workperm =
      NautyVerified.Spec.scatterW ct.2.2.2.firstlab ct.2.2.2.lab ct.2.2.2.workperm n := by
    rw [NautyVerified.Spec.scatter_eq]
  have hτf : (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).gcaFirst = ct.2.2.2.gcaFirst ∧
      (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).gcaCanon = ct.2.2.2.gcaCanon ∧
      (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).cosetindex = ct.2.2.2.cosetindex ∧
      (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).noncheaplevel =
        ct.2.2.2.noncheaplevel ∧
      (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).eqlevCanon = ct.2.2.2.eqlevCanon ∧
      (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).canonlab = ct.2.2.2.canonlab := by
    rw [NautyVerified.Spec.scatter_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpi : ∀ x y, x < n → y < n →
      (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).workperm[x]! =
        (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).workperm[y]! → x = y := by
    rw [hτw]
    exact NautyVerified.Spec.scatterW_inj hsi.workpermSize (fun i hi => hfl i hi)
      (fun v hv => let ⟨i, hi, he⟩ := hfls v hv; ⟨i, hi, he⟩) (fun i hi => hsi.labSmall i hi)
      (fun v hv => let ⟨i, hi, he⟩ := hsi.labSurj v hv; ⟨i, hi, he⟩)
  have hrbx1' : s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := by
    rw [hrbx1, hreg1, hrbx]; exact hrdx
  -- the model of each `autoFirst` exit
  have hKf : Track4.Sp.Hx.classify ctx level nc ct.2.2.2 =
      (.autoFirst, Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2) →
      ∀ (os' : OS) t, os'.stdin = os.stdin →
      SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.leafExit .autoFirst level
          (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2)).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit .autoFirst level
          (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2)).1).2 chain ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (gensWords
          (added (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2)
            (Hex.GraphIso.Nauty.leafExit .autoFirst level
              (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2)).2) n)) ⋆ R))) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level
        (Hex.GraphIso.Nauty.leafExit .autoFirst level
          (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2)).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os', none⟩ := by
    intro e os' t hst hR hrax hTt
    have hK' := hK
    unfold OLeafK at hK'
    rw [e] at hK'
    exact hK' (by simp) chain nd hnd hcok htake os' t hst hR hrax hTt
  have hfitτ : Fits ctx (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).canong.toRows
      (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).canonlab
      (Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2).samerows := by
    rw [NautyVerified.Spec.scatter_eq]; exact hfit
  generalize hτ : Hex.GraphIso.Nauty.scatter ct.2.2.2.firstlab ct.2.2.2 = τ at hms1 hτw hτf hpi hKf hfitτ
  -- 460: `gca_first >= noncheaplevel`?
  obtain ⟨hsi1, hok1, fr1, hv1⟩ := osw_iff.1 hms1
  unfold OAV at hv1
  rw [sep_assoc] at hv1
  refine run019 (oseg_af460 s1 (bssOf S n τ false (chainHead chain) fr1) _ S.M τ.noncheaplevel τ.gcaFirst (by omega)
    (by rw [hτf.2.2.2.1]; omega) (by rw [hτf.1]; omega) rfl rfl rfl hv1) hT1' ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hd2, hrcx2, hrsp2, hdf2, hrdi2, -, hr82, -, hrbx2, hrbp2, h122, h132,
    h142, h152⟩ hT2
  simp only at hpc2 hd2 hrcx2 hrsp2 hdf2 hrdi2 hr82 hrbx2 hrbp2 h122 h132 h142 h152 hT2
  subst hpc2
  have hm2 : t2.dmem =⋆ OSW S ctx τ false chain ⋆
      ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
    rw [hd2]; exact hms1
  have hrsp2' : t2.regs.rsp.toBitVec = E.a := by rw [hrsp2, hrsp1, hreg1]; exact hrsp
  have hdf2' : t2.df = false := by rw [hdf2, hdf1', hdf1, hdf]
  -- the `autoFirst` continuation from 468
  have hfirst : Track4.Sp.Hx.classify ctx level nc ct.2.2.2 = (.autoFirst, τ) → ∀ s3,
      (s3.dmem =⋆ OSW S ctx (omaxSt level τ) false chain ⋆
        ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E))) →
      s3.regs.rsp.toBitVec = E.a → s3.df = false → s3.regs.rdi.toBitVec = S.pWP →
      s3.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M →
      s3.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s3.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level → Tabs s3 →
      Eventually (Proc.step sparseImage) G ⟨⟨s3, chunk019.toExecutable.addrOf 468⟩, os, none⟩ := by
    intro e s3 hm3 hrsp3 hdf3 hrdi3 hrcx3 hr83 hrbx3 hT3
    refine oauto_first E S ctx chain level O R τ b s3 os G (by omega) hED' hal hl
      (by rw [hτf.1]; exact hgf) hpi (by unfold OBody; exact fp_conv (by ac_rfl) hm3) hsv hrsp3 hdf3 hrdi3 hrcx3 hr83
      hrbx3 hT3 ?_
    exact hKf e
  by_cases hg : τ.gcaFirst < τ.noncheaplevel
  · rw [if_pos hg, c19a666_667]
    -- `isautom(g, workperm, ...)`
    refine oiso_call hDB E S ctx τ false chain b (OutState os.out O ⋆ R) t2 os G hal
      (by omega) hED' (by unfold OBody; exact fp_conv (by ac_rfl) hm2) hrsp2' hdf2' (by rw [hrdi2]; exact hrdi1)
      hrcx2 (by rw [hr82]; exact hr81) hT2 ?_
    intro s3 hB3 hrax3 hrsp3 hdf3 hrbx3 hrbp3 h123 h133 h143 h153 hT3
    refine run019 (oseg_af671 s3 _ hrax3) hT3 ?_
    rintro ⟨t4, pc4⟩ ⟨hpc4, hd4, hdf4, hrsp4, -, -, -, -, hrbx4, hrbp4, h124, h134, h144,
      h154⟩ hT4
    simp only at hpc4 hd4 hdf4 hrsp4 hrbx4 hrbp4 h124 h134 h144 h154 hT4
    subst hpc4
    have hm4 : t4.dmem =⋆ OSW S ctx τ false chain ⋆
        ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
      rw [hd4]; exact fp_conv (by ac_rfl) hB3
    have hrbx4' : t4.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := by
      rw [hrbx4, hrbx3, hrbx2]; exact hrbx1'
    by_cases ha : Track4.Sp.Hx.isautom ctx τ.workperm = true
    · rw [if_pos ha]
      -- an automorphism: `autoFirst`
      have e : Track4.Sp.Hx.classify ctx level nc ct.2.2.2 = (.autoFirst, τ) := by
        rw [oclassify_eq, if_neg (fun h => h.1 hef), if_neg (fun h => h hnn),
          if_pos hef, if_pos (Or.inr (by rw [hτ]; exact ha)), hτ]
      refine omax_673 S ctx τ false chain _ level t4 os G hln hm4 hrbx4' hT4 ?_
      intro s5 hm5 hrsp5 hdf5 hrdi5 hrcx5 hr85 hrbx5 hrbp5 h125 h135 h145 h155 hT5
      exact hfirst e s5 hm5 (by rw [hrsp5, hrsp4]; exact hrsp3) (by rw [hdf5, hdf4]; exact hdf3)
        hrdi5 hrcx5 hr85 (by rw [hrbx5]; exact hrbx4') hT5
    · rw [if_neg ha]
      -- not an automorphism: the canonical-label comparison at 115
      have e : Track4.Sp.Hx.classify ctx level nc ct.2.2.2 =
          oclassifyCanon ctx level τ := by
        rw [oclassify_eq, if_neg (fun h => h.1 hef), if_neg (fun h => h hnn),
          if_pos hef, if_neg (fun h => h.elim (fun h' => by have := hτf.1; have := hτf.2.2.2.1; omega)
            (fun h' => ha (by rw [← hτ]; exact h'))), hτ]
      obtain ⟨hsi4, hok4, fr4, hv4⟩ := osw_iff.1 hm4
      obtain ⟨-, -, -, -, -, -, -, hcc1, hcc2, -⟩ := hsi4.scalars
      unfold OAV at hv4
      rw [sep_assoc] at hv4
      refine run019 (oseg_af682i t4 (bssOf S n τ false (chainHead chain) fr4) _ τ.compCanon hcc1 hcc2 rfl rfl hv4) hT4 ?_
      rintro ⟨t5, pc5⟩ ⟨hpc5, hd5, hrcx5, hrsp5, hdf5, -, -, -, -, -, hrbx5, hrbp5, h125, h135,
        h145, h155⟩ hT5
      simp only at hpc5 hd5 hrcx5 hrsp5 hdf5 hrbx5 hrbp5 h125 h135 h145 h155 hT5
      subst hpc5
      have hA5 : OLeafAt E S ctx chain0 level (OutState os.out O ⋆ R) τ b chain nd t5 := by
        refine ⟨hnd, hcok, htake, ?_, hsv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have := osw_statics (by rw [hd5]; exact hm4 :
            t5.dmem =⋆ OSW S ctx τ false chain ⋆
              ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E)))
          unfold OBody; exact fp_conv (by ac_rfl) this
        · rw [hrsp5, hrsp4]; exact hrsp3
        · rw [hdf5, hdf4]; exact hdf3
        · rw [h145, h144, h143, h142, h141, hreg1]; exact hr14
        · rw [h135, h134, h133, h132, h131, hreg1]; exact hr13
        · rw [h155, h154, h153, h152, h151, hreg1]; exact hr15
        · rw [h125, h124, h123, h122, h121, hreg1]; exact hr12
        · rw [hrbp5, hrbp4, hrbp3, hrbp2, hrbp1, hreg1]; exact hrbp
        · rw [hrbx5, hrbx4, hrbx3, hrbx2, hrbx1, hreg1]; exact hrbx
      refine ocanon115 hDB E S ctx chain0 level O R τ b chain nd t5 os G hED hED' hal hl hl1 hln
        hrdi hrsi hrdx (by rw [hτf.2.2.2.1]; exact hnc1) (by rw [hτf.2.2.2.1]; exact hncl)
        (by rw [hτf.2.2.2.2.1]; exact hec) (by rw [hτf.1]; exact hgf) (by rw [hτf.2.1]; exact hgc)
        (by rw [hτf.2.2.1]; exact hci) (by rw [hτf.2.2.2.2.2]; exact hcl)
        (by rw [hτf.2.2.2.2.2]; exact hcls) hfitτ hA5 hrcx5 hT5 ?_
      intro os' t hst hR hrax hTt
      have hK' := hK
      unfold OLeafK at hK'
      rw [e] at hK'
      refine hK' ?_ chain nd hnd hcok htake os' t hst hR hrax hTt
      rcases oclassifyCanon_cases ctx level τ with ⟨h1, -⟩ | ⟨_, h1, -⟩ | h1 <;>
        rw [h1] <;> simp
  · rw [if_neg hg]
    -- `gca_first >= noncheaplevel`: `autoFirst`
    have e : Track4.Sp.Hx.classify ctx level nc ct.2.2.2 = (.autoFirst, τ) := by
      rw [oclassify_eq, if_neg (fun h => h.1 hef), if_neg (fun h => h hnn),
        if_pos hef, if_pos (Or.inl (by have := hτf.1; have := hτf.2.2.2.1; omega)), hτ]
    refine omax_first S ctx τ false chain _ level t2 os G hln hm2
      (by rw [hrbx2]; exact hrbx1') hT2 ?_
    intro s3 hm3 hrsp3 hdf3 hrdi3 hrcx3 hr83 hrbx3 hrbp3 h123 h133 h143 h153 hT3
    exact hfirst e s3 hm3 (by rw [hrsp3]; exact hrsp2') (by rw [hdf3]; exact hdf2')
      (by rw [hrdi3, hrdi2]; exact hrdi1) (by rw [hrcx3]; exact hrcx2)
      (by rw [hr83, hr82]; exact hr81) (by rw [hrbx3, hrbx2]; exact hrbx1') hT3

end C

/-- **`othernode0`'s contract** (`nodes_spec`'s `hbody`, off-path half) with its two leaf sides
discharged: `body_other_at` at `oleaf_first_full` and `oleaf_full2`. -/
theorem body_other_full {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hDB : Dispatch.DispatchBundle UA dR dR) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k)
    (S : SLoc) :
    ∀ level, level ≤ n → NodesAt dR G S (level + 1) →
      ∀ st nc chain O R ra, nodeSpec dR G false S st level nc chain O R ra :=
  body_other_at dR hdR hDB G S oleaf_first_full oleaf_full2

end Track4.Sp.Search.Othernode
