import Track4.Fn.Search.Othernode.AutoProcA
import Track4.Fn.Search.Othernode.AutoFirst2
import Track4.Lib.Dispatch
import Track4.Fn.T3Isautom.Contract

/-!
# `othernode0`: the `isautom` call of the `autoFirst` leaf in the process (667 to 671)

* `oiso_call`: `(*dispatch.isautom)(g, workperm, digraph = 0, m, n)` through `oseg_af667` and
  `Track3.Isautom.dense_t3_isautom_spec` (`t3_isautom`); `eax` is `isautom ctx workperm`.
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
/-- **The `isautom` call** (667 to 671). -/
theorem oiso_call (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (nsp : Bool) (chain : List TcNode) (b : OP → Int) (X : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 240 ≤ E.D)
    (hED' : E.D < 2 ^ 64)
    (hB : OBody E b (OSW S ctx st nsp chain ⋆ X) s)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.pWP)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hT : Tabs s)
    (hk : ∀ s', OBody E b (OSW S ctx st nsp chain ⋆ X) s' →
      s'.regs.rax.toBitVec.setWidth 32 =
        (if Hex.GraphIso.Nauty.isautom ctx st.workperm then 1#32 else 0#32) →
      s'.regs.rsp.toBitVec = E.a → s'.df = false →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 671⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 667⟩, os, none⟩ := by
  have hm0 : s.dmem =⋆ OSW S ctx st nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ X)) :=
    fp_conv (by ac_rfl) hB
  obtain ⟨hsi, hok, fr, h⟩ := osw_iff.1 hm0
  have hMl := hok.Mlt
  have hnl := hok.nlt
  have h1 := h
  unfold OAV at h1
  rw [obody_call E 0 96 (by omega) hED'] at h1
  simp only [Nat.reduceAdd, Nat.zero_add] at h1
  generalize hFr : (oframeR E.a).At b = Fr at h1
  generalize hL : Low E 0 96 = L at h1
  generalize hO0 : Owned 0 (E.a - BitVec.ofNat 64 0) = O0 at h1
  generalize hRs : Reserve 96 (E.a - 8#64) = Rs at h1
  have h2 : s.dmem =⋆ GraphAt S.g S.M S.gw ctx.g ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (StatsAt S.stats st false ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (NautilAt ⋆ (OKeep S st chain ⋆ (Owned 8 (E.a - 8#64) ⋆ (Rs ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ X))))))))))))))) :=
    fp_conv (by ac_rfl) h1
  unfold GraphAt at h2
  obtain ⟨hrows, h3⟩ := sep_pure.1 h2
  generalize hQ : StatsAt S.stats st false ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (AutosAt S.ws S.M S.capD st.autos ⋆ (NautilAt ⋆ (OKeep S st chain ⋆
      (O0 ⋆ (Fr ⋆ (L ⋆ X)))))))))) = Q
  have h4 : s.dmem =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (Owned 8 (E.a - 8#64) ⋆ (Rs ⋆ (CellsAt 8 S.g (words S.gw) (S.M * n) ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ Q)))) := by
    rw [← hQ]; exact fp_conv (by ac_rfl) h3
  refine run019 (oseg_af667 E s _ _ S.g rfl rfl rfl hrsp h4) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrdi1, hrsi1, hrdx1, hrcx1, hr81, hrbx1, hrbp1, h121, h131,
    h141, h151, hm1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrdi1 hrsi1 hrdx1 hrcx1 hr81 hrbx1 hrbp1 h121 h131 h141 h151 hm1 hT1
  subst hpc1
  rw [show Int64.ofBitVec (BitVec.ofInt 64 isautomA) = Int64.ofInt isautomA from rfl]
  rw [← hRs] at hm1
  have hF : t1.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 671) t1.regs.rsp.toBitVec ⋆
      (Reserve 96 t1.regs.rsp.toBitVec ⋆ (CellsAt 8 S.g (words S.gw) (S.M * n) ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ Q)))) := by
    rw [hrsp1]; exact fp_conv (by ac_rfl) hm1
  refine ProcSpec.call (ProcSpec.tabs (Track3.Isautom.dense_t3_isautom_spec ctx.g S.g S.gw S.pWP
    st.workperm S.M (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ Q) _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, hrdi1, by rw [hrsi1]; exact hrdi, hrdx1,
      by rw [hrcx1]; exact hrcx, by rw [hr81]; exact hr8, hrows, hsi.workpermSmall, hok.nM,
      by omega, hT1.2.2.1.1, hT1.2.2.1.2⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
    rw [hrsp1]; simp only [Env.a]; bv_omega
  rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, hm2⟩, hrax2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  rw [hrsp1] at hrsp2 hm2
  refine hk s2 ?_ hrax2 (by rw [hrsp2]; bv_omega) hdf2 (by rw [sbx, hrbx1]) (by rw [sbp, hrbp1])
    (by rw [s12, h121]) (by rw [s13, h131]) (by rw [s14, h141]) (by rw [s15, h151]) hT2
  have h5 : s2.dmem =⋆ GraphAt S.g S.M S.gw ctx.g ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (Q ⋆ (Owned 8 (E.a - 8#64) ⋆
      Reserve 96 (E.a - 8#64))))) := by
    unfold GraphAt
    exact sep_pure.2 ⟨hrows, fp_conv (by ac_rfl) hm2⟩
  rw [← hQ] at h5
  have h6 : s2.dmem =⋆ OSW S ctx st nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ X)) := by
    refine osw_iff.2 ⟨hsi, hok, fr, ?_⟩
    rw [obody_call E 0 96 (by omega) hED']
    simp only [Nat.reduceAdd, Nat.zero_add]
    rw [hFr, hL, hO0]
    unfold OAV
    exact fp_conv (by ac_rfl) h5
  unfold OBody; exact fp_conv (by ac_rfl) h6

end C

end Track4.Search.Othernode
