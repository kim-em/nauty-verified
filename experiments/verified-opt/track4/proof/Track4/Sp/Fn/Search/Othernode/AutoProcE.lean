import Track4.Sp.Fn.Search.Othernode.AutoProcD

/-!
# `othernode0`: the automorphism leaves in the process, part E (`autoCanon`, 780 to 840 / 786)

* `ooj_canon` (780 to 840 / 786): `orbjoin` (`oj_call`), then `numorbits := eax`
  (`oseg_ua781`); to 840 if the number of orbits did not change. Afterwards memory is `OSW` of
  `oadmSt st` (= `admit st`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

open NautyVerified.Spec NautyVerified.Spec.SearchInf in
open Hex.GraphIso.Nauty hiding Search in
theorem oadmSt_sinv {st : Search n} (h : SInv (ofmSt st)) : SInv (oadmSt st) := by
  have hd := joins_desc h.orbitsDesc h.workpermSmall n (Nat.le_refl _)
  have hc := compresses_desc hd n (Nat.le_refl _)
  rw [← orbjoin_eq] at hc
  exact osinv_rest h (h.rest.congrO rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl hc.2 hc.1) rfl rfl

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **780 to 840 / 786**: `orbjoin(orbits, workperm, n)`, `numorbits := eax`; to 840 if the
number of orbits did not change (`ecx` = the old count, saved in `v08`). -/
theorem ooj_canon (E : Env) (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (nsp : Bool) (chain : List TcNode) (b : OP → Int) (X : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 144 ≤ E.D)
    (hED' : E.D < 2 ^ 64)
    (hB : OBody E (setF b .v08 (lo4 st.numorbits (b .v08))) (OSW S ctx (ofmSt st) nsp chain ⋆ X) s)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.orbits) (hrsi : s.regs.rsi.toBitVec = S.pWP)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hr15 : s.regs.r15.toBitVec = S.stats) (hT : Tabs s)
    (hk : ∀ s', OBody E (setF b .v08 (lo4 st.numorbits (b .v08)))
        (OSW S ctx (oadmSt st) nsp chain ⋆ X) s' →
      s'.regs.rax.toBitVec = S.stats →
      s'.regs.rsp.toBitVec = E.a → s'.df = false →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', (if st.numorbits = (oadmSt st).numorbits then
        chunk019.toExecutable.addrOf 840 else chunk019.toExecutable.addrOf 786)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 780⟩, os, none⟩ := by
  generalize hb' : setF b .v08 (lo4 st.numorbits (b .v08)) = b' at hB hk
  have hm0 : s.dmem =⋆ (oframeR E.a).At b' ⋆ (Outer E ⋆ (OSW S ctx (ofmSt st) nsp chain ⋆ X)) := hB
  rw [obody_call E 0 0 (by omega) hED'] at hm0
  simp only [Nat.reduceAdd, Nat.zero_add] at hm0
  generalize hFr : (oframeR E.a).At b' = Fr at hm0
  generalize hL : Low E 0 0 = L at hm0
  generalize hO0 : Owned 0 (E.a - BitVec.ofNat 64 0) = O0 at hm0
  generalize hR0 : Reserve 0 (E.a - 8#64) = R0 at hm0
  have hm1 : s.dmem =⋆ OSW S ctx (ofmSt st) nsp chain ⋆ (Owned 8 (E.a - 8#64) ⋆
      (R0 ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ X))))) := fp_conv (by ac_rfl) hm0
  clear hm0
  obtain ⟨hsi, hok, fr, h⟩ := osw_iff.1 hm1
  have hnl := hok.nlt
  have hno := hsi.numorbitsLe
  have hno0 : st.numorbits ≤ n := hsi.numorbitsLe
  unfold OAV at h
  generalize hQ : nautyR.At (bssOf S n (ofmSt st) nsp (chainHead chain) fr) ⋆
    (StatsAt S.stats (ofmSt st) false ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
    (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
    (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ SgAt S.g S.gl ctx)))))) ⋆
    (OKeep S ctx st chain ⋆ (R0 ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ X))))) = Q
  have h2 : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ Q)) := by
    rw [← hQ]; exact fp_conv (by ac_rfl) h
  refine oj_call 780 12250 (Or.inl ⟨rfl, rfl⟩) E s os G st.orbits st.workperm n S.orbits S.pWP Q
    hal hT hrsp hdf hrdi hrsi hrdx (by omega) hsi.workpermSmall hsi.orbitsDesc h2 ?_
  intro s1 hrsp1 hdf1 hrbx1 hrbp1 h121 h131 h141 h151 hm2 hrax1 hT1
  rw [← hQ] at hm2
  -- the frame slot `v08` holds the old `numorbits`
  have hB1 : OBody E b' (nautyR.At (bssOf S n (ofmSt st) nsp (chainHead chain) fr) ⋆
      (StatsAt S.stats (ofmSt st) false ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ SgAt S.g S.gl ctx)))))))) ⋆
      (OKeep S ctx st chain ⋆ X)) s1 := by
    show s1.dmem =⋆ (oframeR E.a).At b' ⋆ (Outer E ⋆ _)
    rw [obody_call E 0 0 (by omega) hED']
    simp only [Nat.reduceAdd, Nat.zero_add]
    rw [hFr, hL, hO0, hR0]
    exact fp_conv (by ac_rfl) hm2
  have h8 : ∃ F, s1.dmem =⋆ Eq ((Int.toBytes 4 (st.numorbits : Int)).At
      (s1.regs.rsp.toBitVec + 8#64)) ⋆ F := by
    obtain ⟨F, hF⟩ := obody_load4 hB1 .v08 rfl
    rw [← hb', setF_self, lo4_low] at hF
    exact ⟨F, by rw [hrsp1]; exact hF⟩
  have hB1' := hB1
  unfold OBody at hB1'
  have hm3 : s1.dmem =⋆ StatsAt S.stats (ofmSt st) false ⋆
      (nautyR.At (bssOf S n (ofmSt st) nsp (chainHead chain) fr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ SgAt S.g S.gl ctx))))))) ⋆
      (OKeep S ctx st chain ⋆ ((oframeR E.a).At b' ⋆ (Outer E ⋆ X))))) := fp_conv (by ac_rfl) hB1'
  obtain ⟨sfr, hm4⟩ := StatsAt.sep_iff.1 hm3
  have hm5 := fp_conv (Y := nautyR.At (bssOf S n (ofmSt st) nsp (chainHead chain) fr) ⋆
    ((statsR S.stats).At (statsOf (ofmSt st) false sfr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ SgAt S.g S.gl ctx))))))) ⋆
      (OKeep S ctx st chain ⋆ ((oframeR E.a).At b' ⋆ (Outer E ⋆ X)))))) (by ac_rfl) hm4
  have hsi' := oadmSt_sinv hsi
  have hno' : (oadmSt st).numorbits ≤ n := hsi'.numorbitsLe
  refine run019 (oseg_ua781 s1 _ S.stats _ _ st.numorbits (oadmSt st).numorbits (by omega)
    (by omega) rfl (by rw [h151]; exact hr15) hrax1 h8 hm5) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hm6, hrax2, hrsp2, hdf2, hrbx2, hrbp2, h122, h132, h142, h152⟩ hT2
  simp only at hpc2 hm6 hrax2 hrsp2 hdf2 hrbx2 hrbp2 h122 h132 h142 h152 hT2
  subst hpc2
  refine hk t2 ?_ hrax2 (by rw [hrsp2]; exact hrsp1) (by rw [hdf2]; exact hdf1)
    (by rw [hrbx2, hrbx1]) (by rw [hrbp2, hrbp1]) (by rw [h122, h121]) (by rw [h132, h131])
    (by rw [h142, h141]) (by rw [h152, h151]) hT2
  have e : setF (statsOf (ofmSt st) false sfr) .numorbits (oadmSt st).numorbits =
      statsOf (oadmSt st) false sfr := by funext g; cases g <;> rfl
  rw [e] at hm6
  have hm7 : t2.dmem =⋆ StatsAt S.stats (oadmSt st) false ⋆
      (nautyR.At (bssOf S n (ofmSt st) nsp (chainHead chain) fr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ SgAt S.g S.gl ctx))))))) ⋆
      (OKeep S ctx st chain ⋆ ((oframeR E.a).At b' ⋆ (Outer E ⋆ X))))) :=
    StatsAt.sep_iff.2 ⟨sfr, fp_conv (by ac_rfl) hm6⟩
  have hm8 : t2.dmem =⋆ OSW S ctx (oadmSt st) nsp chain ⋆ ((oframeR E.a).At b' ⋆ (Outer E ⋆ X)) := by
    refine osw_iff.2 ⟨hsi', hok, fr, ?_⟩
    unfold OAV
    exact fp_conv (by ac_rfl) hm7
  unfold OBody; exact fp_conv (by ac_rfl) hm8

end C

end Track4.Sp.Search.Othernode
