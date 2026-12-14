import Track4.Sp.Fn.Search.Othernode.AutoProcG
import Track4.Sp.Fn.Search.Othernode.LeafDispatch

/-!
# `othernode0`: the `autoCanon` leaf in the process (740 to the return)

* `oleafExit_canon`: `leafExit .autoCanon level τ` as `omaxSt`, `oadmSt` and `ogenSt`.
* `oauto_canon`: from `OLeafAt` at 740 with `compCanon = 0` (`classify = (.autoCanon,
  scatter canonlab σ)`), the return with `leafExit .autoCanon level (scatter canonlab σ)` and the
  emitted generator's words. This discharges `LeafEq.oleaf_full`'s `hka`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search Track4.Sp.IO
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

theorem omaxSt_fields (level : Nat) (st : Search n) :
    (omaxSt level st).emitted = st.emitted ∧ (omaxSt level st).gcaFirst = st.gcaFirst ∧
      (omaxSt level st).gcaCanon = st.gcaCanon ∧ (omaxSt level st).cosetindex = st.cosetindex ∧
      (omaxSt level st).autos = st.autos ∧ (omaxSt level st).wsCap = st.wsCap ∧
      (omaxSt level st).workperm = st.workperm := by
  unfold omaxSt; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem oleafExit_canon (level : Nat) (st : Search n) (hw : st.wsCap = 500)
    (hs : st.autos.size ≤ 500) :
    Hex.GraphIso.Nauty.leafExit .autoCanon level st =
      if (omaxSt level st).numorbits = (oadmSt (omaxSt level st)).numorbits then
        (.unwind (oadmSt (omaxSt level st)).gcaCanon
          ((oadmSt (omaxSt level st)).gcaCanon != (oadmSt (omaxSt level st)).gcaFirst),
          oadmSt (omaxSt level st))
      else (if (ogenSt (oadmSt (omaxSt level st))).orbits[(ogenSt (oadmSt (omaxSt level st))).cosetindex]! <
          (ogenSt (oadmSt (omaxSt level st))).cosetindex
        then .unwind (ogenSt (oadmSt (omaxSt level st))).gcaFirst false
        else .unwind (ogenSt (oadmSt (omaxSt level st))).gcaCanon
          ((ogenSt (oadmSt (omaxSt level st))).gcaCanon !=
            (ogenSt (oadmSt (omaxSt level st))).gcaFirst),
        ogenSt (oadmSt (omaxSt level st))) := by
  obtain ⟨-, -, -, -, ha, hc, -⟩ := omaxSt_fields level st
  have e0 : Hex.GraphIso.Nauty.leafExit .autoCanon level st = lxBody .autoCanon level (omaxSt level st) := by
    rw [leafExit_eq]
    unfold omaxSt
    by_cases h : level > st.maxlevel
    · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, h⟩), if_pos h]
    · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h' => h h'.2),
        if_neg h]
  rw [e0]
  simp only [lxBody]
  rw [oadmit_eq _ (by rw [hc]; exact hw) (by rw [ha]; exact hs)]
  by_cases h : (omaxSt level st).numorbits = (oadmSt (omaxSt level st)).numorbits
  · rw [if_pos h, if_pos (by rw [beq_iff_eq]; exact h.symm)]
  · rw [if_neg h, if_neg (by rw [beq_iff_eq]; exact fun e => h e.symm)]
    by_cases h2 : (ogenSt (oadmSt (omaxSt level st))).orbits[(ogenSt (oadmSt (omaxSt level st))).cosetindex]! <
        (ogenSt (oadmSt (omaxSt level st))).cosetindex
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

theorem oadded_nil (a : Search n) (level : Nat) :
    added (Hex.GraphIso.Nauty.scatter a.canonlab a) (oadmSt (omaxSt level
      (Hex.GraphIso.Nauty.scatter a.canonlab a))) = [] := by
  have := (omaxSt_fields level (Hex.GraphIso.Nauty.scatter a.canonlab a)).1
  simp only [added, oadmSt, ofmSt, this]; simp

theorem oadded_one (a : Search n) (level : Nat) :
    added (Hex.GraphIso.Nauty.scatter a.canonlab a) (ogenSt (oadmSt (omaxSt level
      (Hex.GraphIso.Nauty.scatter a.canonlab a)))) =
      [(oadmSt (omaxSt level (Hex.GraphIso.Nauty.scatter a.canonlab a))).workperm] := by
  have := (omaxSt_fields level (Hex.GraphIso.Nauty.scatter a.canonlab a)).1
  simp only [added, ogenSt, oadmSt, ofmSt, this]; simp

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **The `autoCanon` leaf** (740 to the return). -/
theorem oauto_canon (E : Env) (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level : Nat) (O : List UInt8) (R : Mem 64 → Prop) (σ : Search n)
    (b : OP → Int) (chain : List TcNode) (nd : TcNode) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hED : 288 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hl : level < 2 ^ 31) (hln : level ≤ n)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hgf : σ.gcaFirst < level) (hgc : σ.gcaCanon < level) (hci : σ.cosetindex < n)
    (hcl : ∀ i < n, σ.canonlab[i]! < n) (hcls : ∀ u < n, ∃ i < n, σ.canonlab[i]! = u)
    (hA : OLeafAt E S ctx chain0 level (OutState os.out O ⋆ R) σ b chain nd s) (hT : Tabs s)
    (hk : ∀ (os' : OS) t, os'.stdin = os.stdin →
      SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.leafExit .autoCanon level
          (Hex.GraphIso.Nauty.scatter σ.canonlab σ)).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit .autoCanon level
          (Hex.GraphIso.Nauty.scatter σ.canonlab σ)).1).2 chain ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (gensWords
          (added (Hex.GraphIso.Nauty.scatter σ.canonlab σ)
            (Hex.GraphIso.Nauty.leafExit .autoCanon level
              (Hex.GraphIso.Nauty.scatter σ.canonlab σ)).2) n)) ⋆ R))) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level
        (Hex.GraphIso.Nauty.leafExit .autoCanon level
          (Hex.GraphIso.Nauty.scatter σ.canonlab σ)).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 740⟩, os, none⟩ := by
  obtain ⟨-, -, -, hB, hsv, hrsp, hdf, -, -, -, h12, -, hrbx⟩ := hA
  have hm : s.dmem =⋆ NautyStatics S ctx σ false false chain ⋆
      ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
  obtain ⟨hsi, hok, -⟩ := NautyStatics.open hm
  have hn1 : 1 ≤ n := hok.n0
  generalize hτ : Hex.GraphIso.Nauty.scatter σ.canonlab σ = τ at hk
  -- `τ`'s facts
  have hτw : τ.workperm = NautyVerified.Spec.scatterW σ.canonlab σ.lab σ.workperm n := by
    rw [← hτ, NautyVerified.Spec.scatter_eq]
  have hτf : τ.gcaFirst = σ.gcaFirst ∧ τ.gcaCanon = σ.gcaCanon ∧ τ.cosetindex = σ.cosetindex ∧
      τ.wsCap = σ.wsCap ∧ τ.autos = σ.autos := by
    rw [← hτ, NautyVerified.Spec.scatter_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpi : ∀ x y, x < n → y < n → (omaxSt level τ).workperm[x]! = (omaxSt level τ).workperm[y]! →
      x = y := by
    rw [(omaxSt_fields level τ).2.2.2.2.2.2, hτw]
    exact NautyVerified.Spec.scatterW_inj hsi.workpermSize (fun i hi => hcl i hi)
      (fun v hv => let ⟨i, hi, he⟩ := hcls v hv; ⟨i, hi, he⟩) (fun i hi => hsi.labSmall i hi)
      (fun v hv => let ⟨i, hi, he⟩ := hsi.labSurj v hv; ⟨i, hi, he⟩)
  obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := omaxSt_fields level τ
  refine oscat_canon S ctx σ false chain _ s os G hn1 hcl hcls hm (by rw [h12]; exact hrdi) hT ?_
  intro s1 hm1 hrsp1 hdf1 hrbx1 hrbp1 h121 h131 h141 h151 hrdi1 hr81 hT1
  rw [hτ] at hm1
  refine omax_canon S ctx τ false chain _ level s1 os G hln hm1
    (by rw [hrbx1, hrbx]; exact hrdx) hT1 ?_
  intro s2 hm2 hrsp2 hdf2 hrdi2 hr82 hrbx2 hrbp2 h122 h132 h142 h152 hT2
  have hB2 : OBody E b (OSW S ctx (omaxSt level τ) false chain ⋆ (Heap ⋆ (OutState os.out O ⋆ R))) s2 := by
    unfold OBody; exact fp_conv (by ac_rfl) hm2
  refine oblk_canon E S ctx (omaxSt level τ) false chain b _ s2 os G hal (by omega) hED' hpi hB2
    (by rw [hrsp2, hrsp1]; exact hrsp) (by rw [hdf2, hdf1, hdf]) (by rw [hrdi2]; exact hrdi1)
    (by rw [hr82]; exact hr81) hT2 ?_
  intro s3 hB3 hrsp3 hdf3 hrdi3 hrsi3 hrdx3 hr153 hrbx3 hrbp3 h123 h133 h143 hT3
  refine ooj_canon E S ctx (omaxSt level τ) false chain b _ s3 os G hal (by omega) hED' hB3 hrsp3
    hdf3 hrdi3 hrsi3 hrdx3 hr153 hT3 ?_
  intro s4 hB4 hrax4 hrsp4 hdf4 hrbx4 hrbp4 h124 h134 h144 h154 hT4
  have hsv' : OSaved E (setF b .v08 (lo4 (omaxSt level τ).numorbits (b .v08))) := hsv.set _ (by decide)
  have hrbx' : s4.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := by
    rw [hrbx4, hrbx3, hrbx2, hrbx1, hrbx]; exact hrdx
  have hsz : (omaxSt level τ).autos.size ≤ 500 := by
    obtain ⟨-, -, fr, W, h⟩ := oav_iff.1 hm
    rw [e5, hτf.2.2.2.2]
    exact oav_autos_size h
  have hle := oleafExit_canon level τ (by rw [hτf.2.2.2.1]; exact hsi.wsCap) (by rw [← e5]; exact hsz)
  rw [hle] at hk
  by_cases hq : (omaxSt level τ).numorbits = (oadmSt (omaxSt level τ)).numorbits
  · rw [if_pos hq]
    rw [if_pos hq] at hk
    refine onochg_canon E S ctx (oadmSt (omaxSt level τ)) chain _ _ level s4 os G (by omega) hED' hl
      (by show (omaxSt level τ).gcaCanon < level; rw [e3, hτf.2.1]; exact hgc) hB4 hsv'
      (by rw [hrsp4]) hdf4 hrbx' hT4 ?_
    intro t hR hrax hTt
    have k := hk os t rfl
    rw [← hτ, oadded_nil, hτ] at k
    simp only [gensWords, decimalLines, List.flatMap_nil, List.append_nil] at k
    exact k hR hrax hTt
  · rw [if_neg hq]
    rw [if_neg hq] at hk
    refine ochg_canon E S ctx (oadmSt (omaxSt level τ)) chain _ O R level s4 os G hal (by omega) hED'
      hl (by show (omaxSt level τ).gcaCanon < level; rw [e3, hτf.2.1]; exact hgc)
      (by show (omaxSt level τ).gcaFirst < level; rw [e2, hτf.1]; exact hgf)
      (by show (omaxSt level τ).cosetindex < n; rw [e4, hτf.2.2.1]; exact hci) hB4 hsv'
      hrsp4 hdf4 hrax4 hrbx' hT4 ?_
    intro os' t hst hR hrax hTt
    have k := hk os' t hst
    rw [← hτ, oadded_one, hτ] at k
    simp only [gensWords, List.flatMap_cons, List.flatMap_nil, List.append_nil] at k
    have ex : exitValue level (if (ogenSt (oadmSt (omaxSt level τ))).orbits[(ogenSt (oadmSt (omaxSt level τ))).cosetindex]! <
          (ogenSt (oadmSt (omaxSt level τ))).cosetindex
        then Hex.GraphIso.Nauty.Generic.Exit.unwind (ogenSt (oadmSt (omaxSt level τ))).gcaFirst false
        else .unwind (ogenSt (oadmSt (omaxSt level τ))).gcaCanon
          ((ogenSt (oadmSt (omaxSt level τ))).gcaCanon != (ogenSt (oadmSt (omaxSt level τ))).gcaFirst)) =
        ((oexA (ogenSt (oadmSt (omaxSt level τ))) : Int), ospA (ogenSt (oadmSt (omaxSt level τ)))) := by
      unfold oexA ospA; split <;> rfl
    rw [ex] at k
    exact k hR hrax hTt

end C

end Track4.Sp.Search.Othernode
