import Track4.Fn.Search.Othernode.AutoProcB
import Track4.Fn.Search.Othernode.LeafAutoF
import Track4.Fn.Search.Othernode.AutoOj

/-!
# `othernode0`: the automorphism leaves in the process, part C (`autoCanon`, 755 to 780)

* `omaxSt`: `leafExit`'s `maxlevel` update; `omax_canon` (755 to 760).
* `ofmSt`: the state after `admit`'s `genTrace` push and `pushAuto (fmperm workperm n)`;
  `oblk_canon` (760 to 780): `fmptr == worktop` (817), `fmperm` (`ofm_call`), the loads at 769
  and `fmptr += 2 M` with the old `numorbits` saved to the frame slot `v08` (775).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open Track4.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

/-- `leafExit`'s `maxlevel` update. -/
abbrev omaxSt (level : Nat) (st : Search n) : Search n :=
  if level > st.maxlevel then { st with maxlevel := level } else st

/-- After `admit`'s `genTrace` push and its `pushAuto (fmperm workperm n)` (full workspace:
last pair replaced). -/
abbrev ofmSt (st : Search n) : Search n :=
  { st with genTrace := st.genTrace.push st.workperm,
            autos := (autos0 st).push (Hex.GraphIso.Nauty.fmperm st.workperm n) }

theorem omaxSt_sinv {level : Nat} {st : Search n} (h : SInv st) (hl : level ≤ n) :
    SInv (omaxSt level st) := by
  unfold omaxSt; split
  · exact osinv_rest h { h.rest with maxlevelLe := hl } rfl rfl
  · exact h

theorem ofmSt_sinv {st : Search n} (h : SInv st) : SInv (ofmSt st) :=
  ⟨h.labSize, h.labSmall, h.labSurj, h.ptnSize, h.ptnVals, h.ptnLast, h.orbitsSmall, h.codesSmall,
    h.firsttcRange, h.workpermSmall, h.samerows, h.orbitsSize, h.workpermSize, h.firstlabSize,
    h.canonlabSize, h.firstcodeSize, h.canoncodeSize, h.firsttcSize, h.canongSize, h.scalars,
    h.wsCap, h.maxlevelLe, h.numorbitsLe, h.orbitsDesc⟩

theorem omax_stats (level : Nat) (st : Search n) (fr : StatsF → Int) :
    (if level > st.maxlevel then setF (statsOf st false fr) .maxlevel level
      else statsOf st false fr) = statsOf (omaxSt level st) false fr := by
  unfold omaxSt; split
  · funext g; cases g <;> rfl
  · rfl

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **755 to 760**: `maxlevel := level` if larger. -/
theorem omax_canon (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (nsp : Bool)
    (chain : List TcNode) (Y : Mem 64 → Prop) (level : Nat) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hl : level ≤ n)
    (hm : s.dmem =⋆ OSW S ctx st nsp chain ⋆ Y)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hT : Tabs s)
    (hk : ∀ s', (s'.dmem =⋆ OSW S ctx (omaxSt level st) nsp chain ⋆ Y) →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rdi = s.regs.rdi →
      s'.regs.r8 = s.regs.r8 → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 760⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 755⟩, os, none⟩ := by
  obtain ⟨hsi, hok, fr, h⟩ := osw_iff.1 hm
  have hnl := hok.nlt
  have hml := hsi.maxlevelLe
  unfold OAV at h
  have h1 : s.dmem =⋆ StatsAt S.stats st false ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))))) ⋆ (OKeep S st chain ⋆ Y))) :=
    fp_conv (by ac_rfl) h
  obtain ⟨sfr, h2⟩ := StatsAt.sep_iff.1 h1
  have h3 := fp_conv (Y := nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
    ((statsR S.stats).At (statsOf st false sfr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))))) ⋆ (OKeep S st chain ⋆ Y)))) (by ac_rfl) h2
  refine run019 (oseg_a755 s _ S.stats _ _ level st.maxlevel (by omega) (by omega) rfl rfl hrbx h3)
    hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hm1, -, hrsp1, hdf1, -, -, -, hrdi1, hrbx1, hrbp1, hr81, -, h121,
    h131, h141, h151⟩ hT1
  simp only at hpc1 hm1 hrsp1 hdf1 hrdi1 hrbx1 hrbp1 hr81 h121 h131 h141 h151 hT1
  subst hpc1
  refine hk t1 ?_ hrsp1 hdf1 hrdi1 hr81 hrbx1 hrbp1 h121 h131 h141 h151 hT1
  rw [omax_stats] at hm1
  refine osw_iff.2 ⟨omaxSt_sinv hsi hl, hok, fr, ?_⟩
  have e : OAV S ctx (omaxSt level st) nsp (chainHead chain) fr (arrInt (omaxSt level st).workperm) =
      (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (StatsAt S.stats (omaxSt level st) false ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))))))) := by
    unfold OAV omaxSt; split <;> rfl
  have e2 : OKeep S (omaxSt level st) chain = OKeep S st chain := by
    unfold omaxSt; split <;> rfl
  rw [e, e2]
  have h4 : t1.dmem =⋆ StatsAt S.stats (omaxSt level st) false ⋆
      (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))))) ⋆ (OKeep S st chain ⋆ Y))) :=
    StatsAt.sep_iff.2 ⟨sfr, fp_conv (by ac_rfl) hm1⟩
  exact fp_conv (by ac_rfl) h4

/-- `OAV`'s parts other than nauty.c's statics, with the workspace `A`. -/
abbrev OAVr (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (A : Array (VSet n × VSet n)) : Mem 64 → Prop :=
  StatsAt S.stats st false ⋆
    (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
    (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
    (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD A ⋆
    (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g)))))))

set_option maxHeartbeats 8000000 in
/-- **765 to 780** (`autoCanon`): `fmperm` into pair `(autos0 st).size`, the loads at 769, the old
`numorbits` to `v08`'s low half and `fmptr += 2 M` at 775. -/
theorem otail765 (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (nsp : Bool) (chain : List TcNode) (b : OP → Int) (fr : NautyF → Int) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 232 ≤ E.D)
    (hED' : E.D < 2 ^ 64) (hsi : SInv st) (hok : S.Ok n) (hsz : st.autos.size ≤ 500)
    (hpi : ∀ x y, x < n → y < n → st.workperm[x]! = st.workperm[y]! → x = y)
    (hm : s.dmem =⋆ nautyR.At (bssOf S n { st with autos := autos0 st } nsp (chainHead chain) fr) ⋆
      (OAVr S ctx st (autos0 st) ⋆ (OKeep S st chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))))))
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.pWP) (hrsi : s.regs.rsi.toBitVec = wsAt S.ws S.M (autos0 st).size)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hT : Tabs s)
    (hk : ∀ s', OBody E (setF b .v08 (lo4 st.numorbits (b .v08)))
        (OSW S ctx (ofmSt st) nsp chain ⋆ (Heap ⋆ Z)) s' →
      s'.regs.rsp.toBitVec = E.a → s'.df = false → s'.regs.rdi.toBitVec = S.orbits →
      s'.regs.rsi.toBitVec = S.pWP → s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s'.regs.r15.toBitVec = S.stats →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 780⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 765⟩, os, none⟩ := by
  have hMl := hok.Mlt
  have hnl := hok.nlt
  have hno := hsi.numorbitsLe
  unfold OAVr at hm
  generalize hb0 : bssOf S n { st with autos := autos0 st } nsp (chainHead chain) fr = b0 at hm
  have hm1 : s.dmem =⋆ CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (AutosAt S.ws S.M S.capD (autos0 st) ⋆ (NautilAt ⋆
      ((nautyR.At b0 ⋆ (StatsAt S.stats st false ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (GraphAt S.g S.M S.gw ctx.g ⋆ OKeep S st chain))))))) ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z)))))) := fp_conv (by ac_rfl) hm
  refine ofm_call 765 17463 (Or.inl ⟨rfl, rfl⟩) E S st.workperm b (autos0 st) _ Z s os G hal hED
    hED' hok (autos0_size hsz) hsi.workpermSize hsi.workpermSmall hpi hm1 hrsp hdf hrdi hrsi hrcx
    hr8 hT ?_
  intro s1 hm2 hrsp1 hdf1 hrbx1 hrbp1 h121 h131 h141 _ hT1
  generalize hp : Hex.GraphIso.Nauty.fmperm st.workperm n = p at hm2
  have hm3 : s1.dmem =⋆ StatsAt S.stats st false ⋆ (nautyR.At b0 ⋆
      ((CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD ((autos0 st).push p) ⋆
      (NautilAt ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (GraphAt S.g S.M S.gw ctx.g ⋆ OKeep S st chain)))))))) ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))))) := fp_conv (by ac_rfl) hm2
  obtain ⟨sfr, hm4⟩ := StatsAt.sep_iff.1 hm3
  generalize hQ : (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD ((autos0 st).push p) ⋆
      (NautilAt ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (GraphAt S.g S.M S.gw ctx.g ⋆ OKeep S st chain)))))))) = Q at hm4
  have hm5 : s1.dmem =⋆ nautyR.At b0 ⋆ ((statsR S.stats).At (statsOf st false sfr) ⋆
      (Q ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))))) := fp_conv (by ac_rfl) hm4
  refine run019 (oseg_oj769 s1 b0 S.stats _ _ S.M n st.numorbits (by omega) (by omega) S.orbits S.pWP
    (by rw [← hb0]; rfl) (by rw [← hb0]; rfl) (by rw [← hb0]; rfl) (by rw [← hb0]; rfl)
    (by rw [← hb0]; rfl) rfl hm5) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hdm2, hr152, hrax2, hrdx2, hrsi2, hrcx2, hrdi2, hrsp2, hdf2, hrbx2,
    hrbp2, h122, h132, h142⟩ hT2
  simp only at hpc2 hdm2 hr152 hrax2 hrdx2 hrsi2 hrcx2 hrdi2 hrsp2 hdf2 hrbx2 hrbp2 h122 h132 h142 hT2
  subst hpc2
  have hB2 : OBody E b (nautyR.At b0 ⋆ ((statsR S.stats).At (statsOf st false sfr) ⋆
      (Q ⋆ (Heap ⋆ Z)))) t2 := by
    unfold OBody; rw [hdm2]; exact fp_conv (by ac_rfl) hm5
  refine run019 (oseg_oj775 E b t2 b0 _ S.M st.numorbits (by omega) (by omega)
    (S.ws + BitVec.ofNat 64 (8 * (2 * S.M * (autos0 st).size))) (by rw [← hb0]; rfl)
    (by rw [hrsp2, hrsp1]) hrax2 hrcx2 hB2) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hB3, hrsp3, hdf3, hrdi3, hrsi3, hrdx3, hrbx3, hrbp3, h123, h133, h143,
    h153⟩ hT3
  simp only at hpc3 hB3 hrsp3 hdf3 hrdi3 hrsi3 hrdx3 hrbx3 hrbp3 h123 h133 h143 h153 hT3
  subst hpc3
  have ew := wsAt_succ S.ws S.M (autos0 st).size
  simp only [wsAt] at ew
  rw [ew, ← hb0, bssOf_setF_fmptr (st := { st with autos := autos0 st }) (st' := ofmSt st)
    ((autos0 st).size + 1) (by simp) rfl] at hB3
  refine hk t3 ?_ (by rw [hrsp3, hrsp2, hrsp1]) (by rw [hdf3, hdf2, hdf1])
    (by rw [hrdi3]; exact hrdi2) (by rw [hrsi3]; exact hrsi2) (by rw [hrdx3]; exact hrdx2)
    (by rw [h153]; exact hr152) (by rw [hrbx3, hrbx2, hrbx1]) (by rw [hrbp3, hrbp2, hrbp1])
    (by rw [h123, h122, h121]) (by rw [h133, h132, h131]) (by rw [h143, h142, h141]) hT3
  unfold OBody at hB3 ⊢
  have hO : s1.dmem = s1.dmem := rfl
  clear hO
  have hm6 : t3.dmem =⋆ OSW S ctx (ofmSt st) nsp chain ⋆
      ((oframeR E.a).At (setF b .v08 (lo4 st.numorbits (b .v08))) ⋆ (Outer E ⋆ (Heap ⋆ Z))) := by
    refine osw_iff.2 ⟨ofmSt_sinv hsi, hok, fr, ?_⟩
    have h7 : t3.dmem =⋆ StatsAt S.stats st false ⋆
        (nautyR.At (bssOf S n (ofmSt st) nsp (chainHead chain) fr) ⋆
        (Q ⋆ ((oframeR E.a).At (setF b .v08 (lo4 st.numorbits (b .v08))) ⋆
        (Outer E ⋆ (Heap ⋆ Z))))) :=
      StatsAt.sep_iff.2 ⟨sfr, fp_conv (by ac_rfl) hB3⟩
    rw [← hQ] at h7
    rw [← hp] at h7
    unfold OAV
    exact fp_conv (by ac_rfl) h7
  exact fp_conv (by ac_rfl) hm6

end C

end Track4.Search.Othernode
