import Track4.Sp.Fn.Search.Othernode.Fmproc

/-!
# `othernode0`: the prune tail in the process (`L4025e4`, index 248, to the return)

HexGraphIso's `pruneReturn level st`, shared by the bad and the better leaf: if
`level != noncheaplevel` the `fmptn` block (`ofm_proc`); then `newlevel` and `needshortprune`
(`oseg_p3`) and the return (`oseg_ret217`), with `eax = newlevel` (`exitValue`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Search.Firstpath (Env Outer fp_conv)

variable {n : Nat}

theorem pushAuto_eqs (st : Search n) (p : VSet n × VSet n) :
    (Hex.GraphIso.Nauty.pushAuto st p).allsamelevel = st.allsamelevel ∧
      (Hex.GraphIso.Nauty.pushAuto st p).eqlevCanon = st.eqlevCanon ∧
      (Hex.GraphIso.Nauty.pushAuto st p).noncheaplevel = st.noncheaplevel ∧
      (Hex.GraphIso.Nauty.pushAuto st p).gcaFirst = st.gcaFirst := by
  unfold Hex.GraphIso.Nauty.pushAuto; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem onewlevel_pushAuto (st : Search n) (p : VSet n × VSet n) :
    onewlevel (Hex.GraphIso.Nauty.pushAuto st p) = onewlevel st := by
  obtain ⟨h1, h2, h3, -⟩ := pushAuto_eqs st p
  unfold onewlevel osave; rw [h1, h2, h3]

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **The prune tail** (248 to the return): `pruneReturn level st`, returning
`exitValue level` of its exit in `eax`. -/
theorem oprune_proc (E : Env) (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (chain : List TcNode) (level : Nat) (b : OP → Int) (Y : Mem 64 → Prop) (s : MachineData)
    (os : OS) (G : Proc → Prop) (hED : 240 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hal : E.r.toNat % 16 = 8) (hl : level < 2 ^ 31) (hnc1 : 1 ≤ st.noncheaplevel)
    (hncl : st.noncheaplevel ≤ level) (hec : 0 ≤ st.eqlevCanon)
    (hB : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s) (hsv : OSaved E b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hrbp : s.regs.rbp.toBitVec = S.ptn)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = 0#32) (hT : Tabs s)
    (hk : ∀ t, SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.pruneReturn level st).2 false
        (exitValue level (Hex.GraphIso.Nauty.pruneReturn level st).1).2 chain ⋆ Y) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofInt 32 (exitValue level (Hex.GraphIso.Nauty.pruneReturn level st).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 248⟩, os, none⟩ := by
  have hm : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
  have hnl := onewlevel_nonneg st hnc1 hec
  refine run019 (oseg_p0 s S ctx st false false chain _ level hl hrbx hm) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hdm1, hrsp1, hdf1, hrdx1, -, -, -, -, hrbx1, hrbp1, -, -, hr121, hr131,
    hr141, hr151⟩ hT1
  simp only at hpc1 hdm1 hrsp1 hdf1 hrdx1 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hT1
  subst hpc1
  by_cases hq : level = st.noncheaplevel
  · rw [_root_.if_pos hq]
    refine run019 (oseg_p3 s1 S ctx st false chain _ level false hl hnc1 hncl hec
      (by rw [hrbx1]; exact hrbx) hrdx1 (by rw [hr151]; exact hr15) (by rw [hdm1]; exact hm))
      hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, hrax2, hrsp2, hdf2, -, -, -, -, -, -⟩ hT2
    simp only at hpc2 hm2 hrax2 hrsp2 hdf2 hT2
    subst hpc2
    have hm2' : s2.dmem =⋆ NautyStatics S ctx st false false chain ⋆
        (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by simpa only [Bool.false_and] using hm2
    have hB2 : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s2 :=
      fp_conv (by ac_rfl) hm2'
    refine run019 (oseg_ret217 E b _ s2 (by omega) hED' _ (by rw [hrsp2, hrsp1]; exact hrsp)
      (by rw [hdf2, hdf1, hdf]) hB2 hsv hrax2) hT2 ?_
    rintro ⟨t, pct⟩ ⟨hpct, hret, hraxt⟩ hTt
    simp only at hpct hret hraxt hTt
    subst hpct
    refine hk t ?_ ?_ hTt
    · rw [pruneReturn_eq, _root_.if_pos hq]; exact hret
    · rw [pruneReturn_eq, _root_.if_pos hq]
      simp only [exitValue]; rw [Int.toNat_of_nonneg hnl]; exact hraxt
  · rw [_root_.if_neg hq]
    have hB1 : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s1 := by
      unfold OBody; rw [hdm1]; exact hB
    refine ofm_proc E S ctx st chain b Y s1 os G hED hED' hal hnc1 hB1 (by rw [hrsp1]; exact hrsp)
      (by rw [hdf1, hdf]) hrdx1 (by rw [hr121]; exact hr12) (by rw [hrbp1]; exact hrbp) hT1 ?_
    intro s2 hB2 hrsp2 hdf2 hrdx2 hr152 hrbx2 _ _ _ _ hT2
    generalize hp : Hex.GraphIso.Nauty.fmptn st.lab st.ptn st.noncheaplevel n = p at hB2
    obtain ⟨e1, e2, e3, e4⟩ := pushAuto_eqs st p
    have hm2 : s2.dmem =⋆ NautyStatics S ctx (Hex.GraphIso.Nauty.pushAuto st p) false false chain ⋆
        (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB2
    refine run019 (oseg_p3 s2 S ctx _ false chain _ level true hl (by rw [e3]; exact hnc1)
      (by rw [e3]; exact hncl) (by rw [e2]; exact hec) (by rw [hrbx2, hrbx1]; exact hrbx)
      (by rw [hrdx2, e3]) (by rw [hr152]; rfl) hm2) hT2 ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hm3, hrax3, hrsp3, hdf3, -, -, -, -, -, -⟩ hT3
    simp only at hpc3 hm3 hrax3 hrsp3 hdf3 hT3
    subst hpc3
    rw [onewlevel_pushAuto, e4, Bool.true_and] at hm3
    rw [onewlevel_pushAuto] at hrax3
    have hB3 : OBody E b (NautyStatics S ctx (Hex.GraphIso.Nauty.pushAuto st p) false
        (onewlevel st != (st.gcaFirst : Int)) chain ⋆ Y) s3 := fp_conv (by ac_rfl) hm3
    refine run019 (oseg_ret217 E b _ s3 (by omega) hED' _ (by rw [hrsp3]; exact hrsp2)
      (by rw [hdf3, hdf2]) hB3 hsv hrax3) hT3 ?_
    rintro ⟨t, pct⟩ ⟨hpct, hret, hraxt⟩ hTt
    simp only at hpct hret hraxt hTt
    subst hpct
    refine hk t ?_ ?_ hTt
    · rw [pruneReturn_eq, _root_.if_neg hq, hp]; exact hret
    · rw [pruneReturn_eq, _root_.if_neg hq]
      simp only [exitValue]; rw [Int.toNat_of_nonneg hnl]; exact hraxt

theorem obadSt_eqs (level : Nat) (st : Search n) :
    (obadSt level st).noncheaplevel = st.noncheaplevel ∧
      (obadSt level st).eqlevCanon = st.eqlevCanon := by
  unfold obadSt; split <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The bad leaf** (`L4025d0`, 240, to the return): `leafExit .bad level st`. -/
theorem obad_proc (E : Env) (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (chain : List TcNode) (level : Nat) (b : OP → Int) (Y : Mem 64 → Prop) (s : MachineData)
    (os : OS) (G : Proc → Prop) (hED : 240 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hal : E.r.toNat % 16 = 8) (hl : level < 2 ^ 31) (hln : level ≤ n)
    (hnc1 : 1 ≤ st.noncheaplevel) (hncl : st.noncheaplevel ≤ level) (hec : 0 ≤ st.eqlevCanon)
    (hB : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s) (hsv : OSaved E b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hrbp : s.regs.rbp.toBitVec = S.ptn)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = 0#32) (hT : Tabs s)
    (hk : ∀ t, SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.leafExit .bad level st).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit .bad level st).1).2 chain ⋆ Y) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofInt 32 (exitValue level (Hex.GraphIso.Nauty.leafExit .bad level st).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 240⟩, os, none⟩ := by
  have hm : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
  refine run019 (oseg_bad s S ctx st false chain _ level hln hrbx hm) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hm1, hrsp1, hdf1, -, -, -, -, hrbx1, hrbp1, -, -, hr121, -, -, hr151⟩ hT1
  simp only at hpc1 hm1 hrsp1 hdf1 hrbx1 hrbp1 hr121 hr151 hT1
  subst hpc1
  obtain ⟨e1, e2⟩ := obadSt_eqs level st
  rw [leafExit_bad] at hk
  exact oprune_proc E S ctx (obadSt level st) chain level b Y s1 os G hED hED' hal hl
    (by rw [e1]; exact hnc1) (by rw [e1]; exact hncl) (by rw [e2]; exact hec)
    (fp_conv (by ac_rfl) hm1) hsv (by rw [hrsp1]; exact hrsp) (by rw [hdf1, hdf])
    (by rw [hrbx1]; exact hrbx) (by rw [hr121]; exact hr12) (by rw [hrbp1]; exact hrbp)
    (by rw [hr151]; exact hr15) hT1 hk

end P

end Track4.Sp.Search.Othernode
