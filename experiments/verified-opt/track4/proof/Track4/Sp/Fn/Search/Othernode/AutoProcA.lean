import Track4.Sp.Fn.Search.Othernode.LeafAutoE
import Track4.Sp.Fn.Search.Othernode.Entry

/-!
# `othernode0`: the automorphism leaves in the process, part A

* `osinv_rest`: `SInv` of a state with the same `lab` and `ptn` from its `SRest`.
* `OSW`: `NautyStatics` with `workperm`'s cells pinned to the model's `workperm`
  (`OAV … (arrInt st.workperm) ⋆ OKeep`), `osw_iff`, `osw_statics` (forget the cells).
* `oscat_canon` (740 to `L402e04`, 755): `oseg_a740` and the scatter loop `osc_loop` at 748;
  afterwards memory is `OSW` of `scatter canonlab st`.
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

/-- `SInv` of a state with the same `lab` and `ptn`, from its `SRest`. -/
theorem osinv_rest {st st' : Search n} (h : SInv st) (hr : SRest st') (h1 : st'.lab = st.lab)
    (h2 : st'.ptn = st.ptn) : SInv st' where
  labSize := by rw [h1]; exact h.labSize
  labSmall := by rw [h1]; exact h.labSmall
  labSurj := by rw [h1]; exact h.labSurj
  ptnSize := by rw [h2]; exact h.ptnSize
  ptnVals := by rw [h2]; exact h.ptnVals
  ptnLast := by rw [h2]; exact h.ptnLast
  orbitsSmall := fun i hi => Nat.lt_of_le_of_lt (hr.orbitsDesc.2 i hi) hi
  codesSmall := hr.codesSmall
  firsttcRange := hr.firsttcRange
  workpermSmall := hr.workpermSmall
  samerows := hr.samerows
  orbitsSize := hr.orbitsDesc.1
  workpermSize := hr.workpermSize
  firstlabSize := hr.firstlabSize
  canonlabSize := hr.canonlabSize
  firstcodeSize := hr.firstcodeSize
  canoncodeSize := hr.canoncodeSize
  firsttcSize := hr.firsttcSize
  canongSize := hr.canongSize
  scalars := hr.scalars
  wsCap := hr.wsCap
  maxlevelLe := hr.maxlevelLe
  numorbitsLe := hr.numorbitsLe
  orbitsDesc := hr.orbitsDesc

/-- `NautyStatics` (with `pre = false`) with `workperm`'s cells holding the model's `workperm`. -/
def OSW (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop := fun m =>
  SInv st ∧ S.Ok n ∧ ∃ fr,
    (OAV S ctx st nsp (chainHead chain) fr (arrInt st.workperm) ⋆ OKeep S ctx st chain) m

theorem osw_iff {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n} {nsp : Bool}
    {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ OSW S ctx st nsp chain ⋆ R) ↔
      SInv st ∧ S.Ok n ∧ ∃ fr, m =⋆ OAV S ctx st nsp (chainHead chain) fr (arrInt st.workperm) ⋆
        (OKeep S ctx st chain ⋆ R) := by
  unfold OSW
  rw [sep_pure, sep_pure, sep_ex]
  simp only [sep_assoc]

theorem osw_statics {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n} {nsp : Bool}
    {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ OSW S ctx st nsp chain ⋆ R) : m =⋆ NautyStatics S ctx st false nsp chain ⋆ R := by
  obtain ⟨hi, hok, fr, h⟩ := osw_iff.1 h
  exact oav_iff.2 ⟨hi, hok, fr, _, h⟩

theorem oav_workperm (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (nsp : Bool)
    (hd : BitVec 64) (fr : NautyF → Int) (W : Nat → Int) (w : Array Nat) :
    OAV S ctx { st with workperm := w } nsp hd fr W = OAV S ctx st nsp hd fr W := rfl

theorem okeep_workperm (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (chain : List TcNode) (w : Array Nat) :
    OKeep S ctx { st with workperm := w } chain = OKeep S ctx st chain := rfl

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **740 to 755**: the scatter `workperm[canonlab[i]] := lab[i]`; afterwards memory is `OSW`
of `scatter canonlab st` (`workperm`'s cells pinned). -/
theorem oscat_canon (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (nsp : Bool)
    (chain : List TcNode) (Y : Mem 64 → Prop) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hn1 : 1 ≤ n) (hcl : ∀ i < n, st.canonlab[i]! < n)
    (hcls : ∀ u < n, ∃ i < n, st.canonlab[i]! = u)
    (hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆ Y)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hT : Tabs s)
    (hk : ∀ s', (s'.dmem =⋆ OSW S ctx (Hex.GraphIso.Nauty.scatter st.canonlab st) nsp chain ⋆ Y) →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rdi.toBitVec = S.pWP → s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 755⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 740⟩, os, none⟩ := by
  obtain ⟨hsi, hok, fr, W, h⟩ := oav_iff.1 hm
  have hnl := hok.nlt
  unfold OAV at h
  generalize hbs : bssOf S n st nsp (chainHead chain) fr = bs at h
  have h0 : s.dmem =⋆ nautyR.At bs ⋆ ((StatsAt S.stats st false ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP W n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (NautilAt ⋆ SgAt S.g S.gl ctx)))))))) ⋆ (OKeep S ctx st chain ⋆ Y)) := by
    exact fp_conv (by ac_rfl) h
  refine run019 (oseg_a740 s bs _ n S.pWP S.pCL hn1 (by omega) (by rw [← hbs]; rfl)
    (by rw [← hbs]; rfl) (by rw [← hbs]; rfl) h0) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hdm1, hrsp1, hdf1, hrdi1, hr91, hrsi1, hrax1, hr81, hrbx1, hrbp1, h121,
    h131, h141, h151⟩ hT1
  simp only at hpc1 hdm1 hrsp1 hdf1 hrdi1 hr91 hrsi1 hrax1 hr81 hrbx1 hrbp1 h121 h131 h141 h151 hT1
  subst hpc1
  have hinj := NautyVerified.Spec.surj_inj (f := fun i => st.canonlab[i]!) (fun i hi => hcl i hi)
    (fun v hv => let ⟨i, hi, he⟩ := hcls v hv; ⟨i, hi, he⟩)
  generalize hK : nautyR.At bs ⋆ (StatsAt S.stats st false ⋆
      (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆
      (AutosAt S.ws S.M S.capD st.autos ⋆ (NautilAt ⋆ SgAt S.g S.gl ctx))))) ⋆
      (OKeep S ctx st chain ⋆ Y) = K
  have hO : OSc S.lab S.pCL S.pWP st.lab st.canonlab K n t1 0 t1 := by
    refine ⟨⟨W, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
    rw [hdm1, ← hK]; exact fp_conv (by ac_rfl) h0
  refine run019 (osc_loop 748 (Or.inr rfl) S.lab S.pCL S.pWP st.lab st.canonlab K n t1
    (by rw [h121]; exact hr12) hr91 hrdi1 (by omega) hcl hinj
    (fun t => t.pc = chunk019.toExecutable.addrOf 755 ∧
      OSc S.lab S.pCL S.pWP st.lab st.canonlab K n t1 n t.data)
    n 0 (by omega) (by omega) t1 hO hrax1 hrsi1 (fun s' h' _ => .done _ ⟨rfl, h'⟩)) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hO2⟩ hT2
  simp only at hpc2 hO2 hT2
  subst hpc2
  obtain ⟨W2, hm2, hW2⟩ := hO2.mem
  have hfin := osc_final (w := st.workperm) hsi.workpermSize hcl hcls hW2
  rw [CellsAt.congr hfin, ← hK] at hm2
  refine hk t2 ?_ (by rw [hO2.rsp, hrsp1]) (by rw [hO2.df, hdf1]) (by rw [hO2.rbx, hrbx1])
    (by rw [hO2.rbp, hrbp1]) (by rw [hO2.r12, h121]) (by rw [hO2.r13, h131])
    (by rw [hO2.r14, h141]) (by rw [hO2.r15, h151]) (by rw [hO2.rdi]; exact hrdi1)
    (by rw [hO2.r8]; exact hr81) hT2
  rw [NautyVerified.Spec.scatter_eq]
  refine osw_iff.2 ⟨osinv_rest hsi (by
      have := hsi.rest.scatter hsi.labSmall st.canonlab
      rwa [NautyVerified.Spec.scatter_eq] at this) rfl rfl, hok, fr, ?_⟩
  rw [oav_workperm, okeep_workperm]
  unfold OAV
  rw [hbs]
  exact fp_conv (by ac_rfl) hm2

end C

end Track4.Sp.Search.Othernode
