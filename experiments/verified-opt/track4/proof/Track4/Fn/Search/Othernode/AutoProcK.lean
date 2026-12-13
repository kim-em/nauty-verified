import Track4.Fn.Search.Othernode.AutoProcG
import Track4.Fn.Search.Othernode.AutoUa3

/-!
# `othernode0`: the `autoFirst` leaf in the process, part K (489 to the return)

* `otail_first` (489 to the return): `orbjoin` (`oj_call`), `numorbits := eax` and
  `numgenerators += 1` (`oseg_ua490`), `userautomproc` (`ua_call` at 498), `doschreier = 0`
  (`oseg_uad` at 504: **`addgenerator` 0x402d22 not reached**), `eax = gca_first` (509) and
  the return through 214.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search Track4.IO
open Hex.GraphIso.Nauty (Search VSet)
open Track4.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **489 to the return** (`autoFirst`). -/
theorem otail_first (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (chain : List TcNode) (b : OP → Int) (O : List UInt8) (R : Mem 64 → Prop) (level : Nat)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 240 ≤ E.D)
    (hED' : E.D < 2 ^ 64) (hl : level < 2 ^ 31) (hgf : st.gcaFirst < level)
    (hB : OBody E b (OSW S ctx (ofmSt st) false chain ⋆ (Heap ⋆ (OutState os.out O ⋆ R))) s)
    (hsv : OSaved E b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.orbits) (hrsi : s.regs.rsi.toBitVec = S.pWP)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hr15 : s.regs.r15.toBitVec = S.stats)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hT : Tabs s)
    (hk : ∀ (os' : OS) t, os'.stdin = os.stdin →
      SysV.Ret E.D (NautyStatics S ctx (ogenSt (oadmSt st)) false false chain ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (genWords (oadmSt st).workperm n)) ⋆ R)))
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (st.gcaFirst : Int) →
      Tabs t → Eventually (Proc.step denseImage) G ⟨⟨t, E.ra⟩, os', none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 489⟩, os, none⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (OSW S ctx (ofmSt st) false chain ⋆
      (Heap ⋆ (OutState os.out O ⋆ R)))) := hB
  rw [obody_call E 0 0 (by omega) hED'] at hm0
  simp only [Nat.reduceAdd, Nat.zero_add] at hm0
  generalize hFr : (oframeR E.a).At b = Fr at hm0
  generalize hL : Low E 0 0 = L at hm0
  generalize hO0 : Owned 0 (E.a - BitVec.ofNat 64 0) = O0 at hm0
  generalize hR0 : Reserve 0 (E.a - 8#64) = R0 at hm0
  have hm1 : s.dmem =⋆ OSW S ctx (ofmSt st) false chain ⋆ (Owned 8 (E.a - 8#64) ⋆
      (R0 ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ (Heap ⋆ (OutState os.out O ⋆ R))))))) := fp_conv (by ac_rfl) hm0
  clear hm0
  obtain ⟨hsi, hok, fr, h⟩ := osw_iff.1 hm1
  have hnl := hok.nlt
  have hsi' := oadmSt_sinv hsi
  have hno' : (oadmSt st).numorbits ≤ n := hsi'.numorbitsLe
  unfold OAV at h
  generalize hQ : nautyR.At (bssOf S n (ofmSt st) false (chainHead chain) fr) ⋆
    (StatsAt S.stats (ofmSt st) false ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
    (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
    (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g)))))) ⋆
    (OKeep S st chain ⋆ (R0 ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ (Heap ⋆ (OutState os.out O ⋆ R))))))) = Q
  have h2 : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ Q)) := by
    rw [← hQ]; exact fp_conv (by ac_rfl) h
  refine oj_call 489 13480 (Or.inr ⟨rfl, rfl⟩) E s os G st.orbits st.workperm n S.orbits S.pWP Q
    hal hT hrsp hdf hrdi hrsi hrdx (by omega) hsi.workpermSmall hsi.orbitsDesc h2 ?_
  intro s1 hrsp1 hdf1 hrbx1 hrbp1 h121 h131 h141 h151 hm2 hrax1 hT1
  rw [← hQ] at hm2
  have hm3 : s1.dmem =⋆ StatsAt S.stats (ofmSt st) false ⋆
      (nautyR.At (bssOf S n (ofmSt st) false (chainHead chain) fr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g)))))) ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (OKeep S st chain ⋆
      (Owned 8 (E.a - 8#64) ⋆ (R0 ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ (Heap ⋆ (OutState os.out O ⋆ R))))))))))) :=
    fp_conv (by ac_rfl) hm2
  obtain ⟨sfr, hm4⟩ := StatsAt.sep_iff.1 hm3
  have hm5 := fp_conv (Y := nautyR.At (bssOf S n (ofmSt st) false (chainHead chain) fr) ⋆
    ((statsR S.stats).At (statsOf (ofmSt st) false sfr) ⋆ ((CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g)))))) ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (OKeep S st chain ⋆
      (Owned 8 (E.a - 8#64) ⋆ (R0 ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ (Heap ⋆ (OutState os.out O ⋆ R))))))))))))
    (by ac_rfl) hm4
  refine run019 (oseg_ua490 s1 _ S.stats _ _ (oadmSt st).numorbits st.numgenerators (by omega) rfl rfl
    rfl (by rw [h151]; exact hr15) hrax1 hm5) hT1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hm6, hrax2, hr102, hrsp2, hdf2, hrbx2, hrbp2, h122, h132, h142, h152⟩ hT2
  simp only at hpc2 hm6 hrax2 hr102 hrsp2 hdf2 hrbx2 hrbp2 h122 h132 h142 h152 hT2
  subst hpc2
  have e : setF (setF (statsOf (ofmSt st) false sfr) .numorbits (oadmSt st).numorbits)
      .numgenerators ((st.numgenerators : Int) + 1) =
      statsOf (ogenSt (oadmSt st)) false sfr := by
    funext g; cases g <;> first | rfl | simp [statsOf, setF, ogenSt]
  rw [e] at hm6
  -- re-fold the frame and split it for the `userautomproc` call
  have eF : Owned 8 (E.a - 8#64) ⋆ (R0 ⋆ (O0 ⋆ (Fr ⋆ L))) = (oframeR E.a).At b ⋆ Outer E := by
    have := obody_call E 0 0 (by omega) hED' b emp
    simp only [Nat.reduceAdd, Nat.zero_add] at this
    rw [hFr, hL, hO0, hR0] at this
    simp only [sep_emp] at this
    rw [hFr, this] <;> ac_rfl
  have hm7 : s2.dmem =⋆ nautyR.At (bssOf S n (ofmSt st) false (chainHead chain) fr) ⋆
      ((statsR S.stats).At (statsOf (ogenSt (oadmSt st)) false sfr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g)))))) ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (OKeep S st chain ⋆
      (((oframeR E.a).At b ⋆ Outer E) ⋆ (Heap ⋆ (OutState os.out O ⋆ R))))))) := by
    rw [← eF]; exact fp_conv (by ac_rfl) hm6
  have e80 := obody_call E 0 80 (by omega) hED' b emp
  simp only [Nat.reduceAdd, Nat.zero_add, sep_emp] at e80
  rw [e80] at hm7
  generalize hL2 : Low E 0 80 = L2 at hm7
  generalize hO02 : Owned 0 (E.a - BitVec.ofNat 64 0) = O02 at hm7
  generalize hP : CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.orbits (arrInt (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (AutosAt S.ws S.M S.capD (ofmSt st).autos ⋆ (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))) = P
    at hm7
  rw [hFr] at hm7
  have hm8 : s2.dmem =⋆ nautyR.At (bssOf S n (ofmSt st) false (chainHead chain) fr) ⋆
      ((statsR S.stats).At (statsOf (ogenSt (oadmSt st)) false sfr) ⋆ (Owned 8 (E.a - 8#64) ⋆
      (Reserve 80 (E.a - 8#64) ⋆ (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (OutState os.out O ⋆ (P ⋆ (OKeep S st chain ⋆ (O02 ⋆ (Fr ⋆ (L2 ⋆ (Heap ⋆ R))))))))))) :=
    fp_conv (by ac_rfl) hm7
  refine ua_call 498 (Or.inr rfl) E s2 os G _ S.stats _ st.workperm n S.pWP O _ hal hT2
    (by rw [hrsp2]; exact hrsp1) (by rw [hdf2]; exact hdf1) rfl rfl hrax2 hr102
    (by omega) (fun i hi => by have : st.workperm[i]! < n := hsi.workpermSmall i hi; omega) hm8 ?_
  intro os' s3 hst hrsp3 hdf3 hrbx3 hrbp3 h123 h133 h143 h153 hm9 hT3
  refine run019 (oseg_uad 504 509 (Or.inr ⟨rfl, rfl⟩) s3 _ _ rfl hm9) hT3 ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, hdm4, hrsp4, hdf4, hrbx4, -⟩ hT4
  simp only at hpc4 hdm4 hrsp4 hdf4 hrbx4 hT4
  subst hpc4
  have eF2 : Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 8#64) ⋆ (O02 ⋆ (Fr ⋆ L2))) =
      (oframeR E.a).At b ⋆ Outer E := by
    have := obody_call E 0 80 (by omega) hED' b emp
    simp only [Nat.reduceAdd, Nat.zero_add] at this
    rw [hFr, hL2, hO02] at this
    simp only [sep_emp] at this
    rw [hFr, this] <;> ac_rfl
  have hm10 : s4.dmem =⋆ NautyStatics S ctx (ogenSt (oadmSt st)) false false chain ⋆
      ((Heap ⋆ (OutState os'.out (O ++ decimalLines (genWords st.workperm n)) ⋆ R)) ⋆
      ((oframeR E.a).At b ⋆ Outer E)) := by
    rw [hdm4]
    have h5 : s3.dmem =⋆ StatsAt S.stats (ogenSt (oadmSt st)) false ⋆
        (nautyR.At (bssOf S n (ofmSt st) false (chainHead chain) fr) ⋆
        (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (P ⋆ (OKeep S st chain ⋆
        ((Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 8#64) ⋆ (O02 ⋆ (Fr ⋆ L2)))) ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (genWords st.workperm n)) ⋆ R))))))) :=
      StatsAt.sep_iff.2 ⟨sfr, fp_conv (by ac_rfl) hm9⟩
    rw [eF2, ← hP] at h5
    refine osw_statics (osw_iff.2 ⟨ogenSt_sinv hsi', hok, fr, ?_⟩)
    unfold OAV
    exact fp_conv (by ac_rfl) h5
  refine run019 (oseg_a509 s4 S ctx (ogenSt (oadmSt st)) false false chain _ hm10) hT4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hdm5, hrax5, hrsp5, hdf5, hrbx5, -⟩ hT5
  simp only at hpc5 hdm5 hrax5 hrsp5 hdf5 hrbx5 hT5
  subst hpc5
  have e214 : chunk019.toExecutable.addrOf 214 =
      (if false = true then chunk019.toExecutable.addrOf 287 else chunk019.toExecutable.addrOf 214) :=
    rfl
  rw [e214]
  refine oexit E S ctx (ogenSt (oadmSt st)) chain b _ level st.gcaFirst false s5 os' G hED hED' hl hgf
    ?_ hsv (by rw [hrsp5, hrsp4]; exact hrsp3) (by rw [hdf5, hdf4]; exact hdf3)
    (by rw [hrbx5, hrbx4, hrbx3, hrbx2, hrbx1]; exact hrbx) hrax5 hT5 (fun t h1 h2 h3 => hk os' t hst h1 h2 h3)
  unfold OBody; rw [hdm5]; exact fp_conv (by ac_rfl) hm10

end C

end Track4.Search.Othernode
