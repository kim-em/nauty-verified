import Track4.Fn.Search.Othernode.AutoProcC
import Track4.Fn.Search.Othernode.AutoFirst2
import Track4.Fn.Search.Othernode.AutoFirst3

/-!
# `othernode0`: the `autoFirst` leaf's `maxlevel` update in the process

* `omax_first` (464 to 468), `omax_673` (673 to 468, after `isautom` succeeded).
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

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **464 to 468** (`autoFirst`): `maxlevel := level` if larger. -/
theorem omax_first (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (nsp : Bool)
    (chain : List TcNode) (Y : Mem 64 → Prop) (level : Nat) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hl : level ≤ n)
    (hm : s.dmem =⋆ OSW S ctx st nsp chain ⋆ Y)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hT : Tabs s)
    (hk : ∀ s', (s'.dmem =⋆ OSW S ctx (omaxSt level st) nsp chain ⋆ Y) →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rdi = s.regs.rdi → s'.regs.rcx = s.regs.rcx →
      s'.regs.r8 = s.regs.r8 → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 468⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 464⟩, os, none⟩ := by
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
  refine run019 (oseg_af464 s _ S.stats _ _ level st.maxlevel (by omega) (by omega) rfl rfl hrbx h3)
    hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hm1, -, hrsp1, hdf1, hrcx1, -, -, hrdi1, hrbx1, hrbp1, hr81, -, h121,
    h131, h141, h151⟩ hT1
  simp only at hpc1 hm1 hrsp1 hdf1 hrcx1 hrdi1 hrbx1 hrbp1 hr81 h121 h131 h141 h151 hT1
  subst hpc1
  refine hk t1 ?_ hrsp1 hdf1 hrdi1 hrcx1 hr81 hrbx1 hrbp1 h121 h131 h141 h151 hT1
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

set_option maxHeartbeats 8000000 in
/-- **673 to 468** (`isautom` succeeded): `maxlevel := level` if larger, `r8d = n`, `rdi = workperm`, `ecx = m`. -/
theorem omax_673 (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (nsp : Bool)
    (chain : List TcNode) (Y : Mem 64 → Prop) (level : Nat) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hl : level ≤ n)
    (hm : s.dmem =⋆ OSW S ctx st nsp chain ⋆ Y)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hT : Tabs s)
    (hk : ∀ s', (s'.dmem =⋆ OSW S ctx (omaxSt level st) nsp chain ⋆ Y) →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rdi.toBitVec = S.pWP →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 468⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 673⟩, os, none⟩ := by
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
  have hMl := hok.Mlt
  refine run019 (oseg_af673 s _ S.stats _ _ level st.maxlevel n S.M (by omega) (by omega) (by omega)
    (by omega) S.pWP rfl rfl rfl rfl rfl hrbx h3)
    hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hm1, -, hr81, hrdi1, hrcx1, hrsp1, hdf1, -, hrbx1, hrbp1, h121,
    h131, h141, h151⟩ hT1
  simp only at hpc1 hm1 hrsp1 hdf1 hrdi1 hrcx1 hrbx1 hrbp1 hr81 h121 h131 h141 h151 hT1
  subst hpc1
  refine hk t1 ?_ hrsp1 hdf1 hrdi1 hrcx1 hr81 hrbx1 hrbp1 h121 h131 h141 h151 hT1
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

end C

end Track4.Search.Othernode
