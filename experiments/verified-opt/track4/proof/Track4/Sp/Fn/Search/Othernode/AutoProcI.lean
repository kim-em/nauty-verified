import Track4.Sp.Fn.Search.Othernode.AutoProcA
import Track4.Sp.Fn.Search.Othernode.AutoFirst4

/-!
# `othernode0`: the `autoFirst` leaf in the process, part I

* `oscat_first` (445 to `L40291c`, 460): `oseg_a445` and the scatter loop at 452; afterwards
  memory is `OSW` of `scatter firstlab st`.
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

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **445 to 460**: the scatter `workperm[firstlab[i]] := lab[i]`; afterwards memory is `OSW`
of `scatter firstlab st` (`workperm`'s cells pinned). -/
theorem oscat_first (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (nsp : Bool)
    (chain : List TcNode) (Y : Mem 64 → Prop) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hn1 : 1 ≤ n) (hfl : ∀ i < n, st.firstlab[i]! < n)
    (hfls : ∀ u < n, ∃ i < n, st.firstlab[i]! = u)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆ Y)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hT : Tabs s)
    (hk : ∀ s', (s'.dmem =⋆ OSW S ctx (Hex.GraphIso.Nauty.scatter st.firstlab st) nsp chain ⋆ Y) →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rdi.toBitVec = S.pWP → s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 460⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 445⟩, os, none⟩ := by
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
  refine run019 (oseg_a445 s bs _ n S.pWP S.pFL hn1 (by omega) (by rw [← hbs]; rfl)
    (by rw [← hbs]; rfl) hr8 h0) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hdm1, hrsp1, hdf1, hrdi1, hr91, hrsi1, hrax1, hr81, hrbx1, hrbp1, h121,
    h131, h141, h151⟩ hT1
  simp only at hpc1 hdm1 hrsp1 hdf1 hrdi1 hr91 hrsi1 hrax1 hr81 hrbx1 hrbp1 h121 h131 h141 h151 hT1
  subst hpc1
  have hinj := NautyVerified.Spec.surj_inj (f := fun i => st.firstlab[i]!) (fun i hi => hfl i hi)
    (fun v hv => let ⟨i, hi, he⟩ := hfls v hv; ⟨i, hi, he⟩)
  generalize hK : nautyR.At bs ⋆ (StatsAt S.stats st false ⋆
      (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (AutosAt S.ws S.M S.capD st.autos ⋆ (NautilAt ⋆ SgAt S.g S.gl ctx))))) ⋆
      (OKeep S ctx st chain ⋆ Y) = K
  have hO : OSc S.lab S.pFL S.pWP st.lab st.firstlab K n t1 0 t1 := by
    refine ⟨⟨W, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
    rw [hdm1, ← hK]; exact fp_conv (by ac_rfl) h0
  refine run019 (osc_loop 452 (Or.inl rfl) S.lab S.pFL S.pWP st.lab st.firstlab K n t1
    (by rw [h121]; exact hr12) hr91 hrdi1 (by omega) hfl hinj
    (fun t => t.pc = chunk019.toExecutable.addrOf 460 ∧
      OSc S.lab S.pFL S.pWP st.lab st.firstlab K n t1 n t.data)
    n 0 (by omega) (by omega) t1 hO hrax1 hrsi1 (fun s' h' _ => .done _ ⟨c19a459_460, h'⟩)) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hO2⟩ hT2
  simp only at hpc2 hO2 hT2
  subst hpc2
  obtain ⟨W2, hm2, hW2⟩ := hO2.mem
  have hfin := osc_final (w := st.workperm) hsi.workpermSize hfl hfls hW2
  rw [CellsAt.congr hfin, ← hK] at hm2
  refine hk t2 ?_ (by rw [hO2.rsp, hrsp1]) (by rw [hO2.df, hdf1]) (by rw [hO2.rbx, hrbx1])
    (by rw [hO2.rbp, hrbp1]) (by rw [hO2.r12, h121]) (by rw [hO2.r13, h131])
    (by rw [hO2.r14, h141]) (by rw [hO2.r15, h151]) (by rw [hO2.rdi]; exact hrdi1)
    (by rw [hO2.r8, hr81]; exact hr8) hT2
  rw [NautyVerified.Spec.scatter_eq]
  refine osw_iff.2 ⟨osinv_rest hsi (by
      have := hsi.rest.scatter hsi.labSmall st.firstlab
      rwa [NautyVerified.Spec.scatter_eq] at this) rfl rfl, hok, fr, ?_⟩
  rw [oav_workperm, okeep_workperm]
  unfold OAV
  rw [hbs]
  exact fp_conv (by ac_rfl) hm2

end C

end Track4.Sp.Search.Othernode
