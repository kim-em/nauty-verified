import Track4.Fn.Search.Othernode.AutoProcF

/-!
# `othernode0`: the automorphism leaves in the process, part G (`autoCanon`, 840 / 786 to the
return)

* `onochg_canon` (840): the orbits did not change; return `gca_canon`.
* `ogenSt`: `numgenerators + 1` and the emission; `ochg_canon` (786): `numgenerators += 1`,
  `userautomproc` (`ua_call`), `doschreier = 0` (`oseg_uad`: `addgenerator` 0x402f74 not
  reached), the exit at 806 (`oseg_a806`).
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

/-- A new generator: `numgenerators + 1` and `workperm` emitted. -/
abbrev ogenSt (st : Search n) : Search n :=
  { st with numgenerators := st.numgenerators + 1, emitted := st.emitted.push st.workperm }

theorem ogenSt_sinv {st : Search n} (h : SInv st) : SInv (ogenSt st) :=
  ⟨h.labSize, h.labSmall, h.labSurj, h.ptnSize, h.ptnVals, h.ptnLast, h.orbitsSmall, h.codesSmall,
    h.firsttcRange, h.workpermSmall, h.samerows, h.orbitsSize, h.workpermSize, h.firstlabSize,
    h.canonlabSize, h.firstcodeSize, h.canoncodeSize, h.firsttcSize, h.canongSize, h.scalars,
    h.wsCap, h.maxlevelLe, h.numorbitsLe, h.orbitsDesc⟩

theorem opc_sp (gc gf : Nat) :
    (letI := chunk019_layout; if gc = gf then chunk019.toExecutable.addrOf 214
      else chunk019.toExecutable.addrOf 287) =
    (letI := chunk019_layout; if (gc != gf) = true then chunk019.toExecutable.addrOf 287
      else chunk019.toExecutable.addrOf 214) := by
  by_cases h : gc = gf <;> simp [h]

/-- The exit flag of a changed-orbits `autoCanon` leaf. -/
abbrev ospA (st : Search n) : Bool :=
  if st.orbits[st.cosetindex]! < st.cosetindex then false else st.gcaCanon != st.gcaFirst

theorem opcA_sp (st : Search n) :
    opcA st = (letI := chunk019_layout; if ospA st = true then chunk019.toExecutable.addrOf 287
      else chunk019.toExecutable.addrOf 214) := by
  unfold opcA ospA
  by_cases h : st.orbits[st.cosetindex]! < st.cosetindex
  · simp [h]
  · by_cases h' : st.gcaCanon = st.gcaFirst <;> simp [h, h']

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **840 to the return**: `eax = gca_canon`, `needshortprune := (gca_canon ≠ gca_first)`. -/
theorem onochg_canon (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (chain : List TcNode) (b : OP → Int) (Y : Mem 64 → Prop) (level : Nat)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hED : 240 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hl : level < 2 ^ 31) (hgc : st.gcaCanon < level)
    (hB : OBody E b (OSW S ctx st false chain ⋆ Y) s) (hsv : OSaved E b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hT : Tabs s)
    (hk : ∀ t, SysV.Ret E.D (NautyStatics S ctx st false (st.gcaCanon != st.gcaFirst) chain ⋆ Y)
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (st.gcaCanon : Int) →
      Tabs t → Eventually (Proc.step denseImage) G ⟨⟨t, E.ra⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 840⟩, os, none⟩ := by
  have hm : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    osw_statics (fp_conv (by ac_rfl) hB)
  refine run019 (oseg_a840 s S ctx st false false chain _ hm) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hdm1, hrax1, hrsp1, hdf1, hrbx1, -⟩ hT1
  simp only at hpc1 hdm1 hrax1 hrsp1 hdf1 hrbx1 hT1
  subst hpc1
  rw [opc_sp]
  refine oexit E S ctx st chain b Y level st.gcaCanon _ s1 os G hED hED' hl hgc ?_ hsv
    (by rw [hrsp1]; exact hrsp) (by rw [hdf1, hdf]) (by rw [hrbx1]; exact hrbx) hrax1 hT1 hk
  unfold OBody; rw [hdm1]; exact fp_conv (by ac_rfl) hm

set_option maxHeartbeats 8000000 in
/-- **786 to the return**: a new generator. -/
theorem ochg_canon (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (chain : List TcNode) (b : OP → Int) (O : List UInt8) (R : Mem 64 → Prop) (level : Nat)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 240 ≤ E.D)
    (hED' : E.D < 2 ^ 64) (hl : level < 2 ^ 31) (hgc : st.gcaCanon < level)
    (hgf : st.gcaFirst < level) (hci : st.cosetindex < n)
    (hB : OBody E b (OSW S ctx st false chain ⋆ (Heap ⋆ (OutState os.out O ⋆ R))) s)
    (hsv : OSaved E b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false) (hrax : s.regs.rax.toBitVec = S.stats)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hT : Tabs s)
    (hk : ∀ (os' : OS) t, os'.stdin = os.stdin →
      SysV.Ret E.D (NautyStatics S ctx (ogenSt st) false (ospA (ogenSt st)) chain ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (genWords st.workperm n)) ⋆ R))) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (oexA (ogenSt st) : Int) →
      Tabs t → Eventually (Proc.step denseImage) G ⟨⟨t, E.ra⟩, os', none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 786⟩, os, none⟩ := by
  have hm0 : s.dmem =⋆ OSW S ctx st false chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆
      (Heap ⋆ (OutState os.out O ⋆ R)))) := fp_conv (by ac_rfl) hB
  obtain ⟨hsi, hok, fr, h⟩ := osw_iff.1 hm0
  have hnl := hok.nlt
  unfold OAV at h
  have h1 : s.dmem =⋆ StatsAt S.stats st false ⋆ (nautyR.At (bssOf S n st false (chainHead chain) fr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))))) ⋆ (OKeep S st chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ (OutState os.out O ⋆ R))))))) :=
    fp_conv (by ac_rfl) h
  obtain ⟨sfr, h2⟩ := StatsAt.sep_iff.1 h1
  have h3 := fp_conv (Y := nautyR.At (bssOf S n st false (chainHead chain) fr) ⋆
    ((statsR S.stats).At (statsOf st false sfr) ⋆
      ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))))) ⋆ (OKeep S st chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ (OutState os.out O ⋆ R)))))))) (by ac_rfl) h2
  refine run019 (oseg_ua786 s _ S.stats _ _ st.numgenerators rfl rfl rfl hrax h3) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hm1, hrax1, hr101, hrsp1, hdf1, hrbx1, hrbp1, h121, h131, h141,
    h151⟩ hT1
  simp only at hpc1 hm1 hrax1 hr101 hrsp1 hdf1 hrbx1 hrbp1 h121 h131 h141 h151 hT1
  subst hpc1
  have e : setF (statsOf st false sfr) .numgenerators ((st.numgenerators : Int) + 1) =
      statsOf (ogenSt st) false sfr := by
    funext g; cases g <;> first | rfl | simp [statsOf, setF, ogenSt]
  rw [e] at hm1
  rw [obody_call E 0 80 (by omega) hED'] at hm1
  simp only [Nat.reduceAdd, Nat.zero_add] at hm1
  generalize hFr : (oframeR E.a).At b = Fr at hm1
  generalize hL : Low E 0 80 = L at hm1
  generalize hO0 : Owned 0 (E.a - BitVec.ofNat 64 0) = O0 at hm1
  have hm1' : s1.dmem =⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (AutosAt S.ws S.M S.capD st.autos ⋆ (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g)))))) ⋆
      (nautyR.At (bssOf S n st false (chainHead chain) fr) ⋆
      ((statsR S.stats).At (statsOf (ogenSt st) false sfr) ⋆ (Owned 8 (E.a - 8#64) ⋆
      (Reserve 80 (E.a - 8#64) ⋆ (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (OutState os.out O ⋆ (OKeep S st chain ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ (Heap ⋆ R))))))))))) :=
    fp_conv (by ac_rfl) hm1
  clear hm1
  generalize hQ : CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (AutosAt S.ws S.M S.capD st.autos ⋆ (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))) = Q at hm1'
  have hm2 : s1.dmem =⋆ nautyR.At (bssOf S n st false (chainHead chain) fr) ⋆
      ((statsR S.stats).At (statsOf (ogenSt st) false sfr) ⋆ (Owned 8 (E.a - 8#64) ⋆
      (Reserve 80 (E.a - 8#64) ⋆ (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (OutState os.out O ⋆ (Q ⋆ (OKeep S st chain ⋆ (O0 ⋆ (Fr ⋆ (L ⋆ (Heap ⋆ R))))))))))) :=
    fp_conv (by ac_rfl) hm1'
  refine ua_call 796 (Or.inl rfl) E s1 os G _ S.stats _ st.workperm n S.pWP O _ hal hT1
    (by rw [hrsp1]; exact hrsp) (by rw [hdf1, hdf]) rfl rfl (by rw [hrax1]; exact hrax) hr101
    (by omega) (fun i hi => by have := hsi.workpermSmall i hi; omega) hm2 ?_
  intro os' s2 hst hrsp2 hdf2 hrbx2 hrbp2 h122 h132 h142 h152 hm3 hT2
  refine run019 (oseg_uad 802 806 (Or.inl ⟨rfl, rfl⟩) s2 _ _ rfl hm3) hT2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hdm3, hrsp3, hdf3, hrbx3, -⟩ hT3
  simp only at hpc3 hdm3 hrsp3 hdf3 hrbx3 hT3
  subst hpc3
  have hm4 : s3.dmem =⋆ NautyStatics S ctx (ogenSt st) false false chain ⋆
      ((Heap ⋆ (OutState os'.out (O ++ decimalLines (genWords st.workperm n)) ⋆ R)) ⋆
      ((oframeR E.a).At b ⋆ Outer E)) := by
    rw [hdm3]
    have h5 : s2.dmem =⋆ StatsAt S.stats (ogenSt st) false ⋆
        (nautyR.At (bssOf S n st false (chainHead chain) fr) ⋆
        (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆ (Q ⋆ (OKeep S st chain ⋆
        ((Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 8#64) ⋆ (O0 ⋆ (Fr ⋆ L)))) ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (genWords st.workperm n)) ⋆ R))))))) :=
      StatsAt.sep_iff.2 ⟨sfr, fp_conv (by ac_rfl) hm3⟩
    have e1 : Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 8#64) ⋆ (O0 ⋆ (Fr ⋆ L))) =
        (oframeR E.a).At b ⋆ Outer E := by
      have := obody_call E 0 80 (by omega) hED' b emp
      simp only [Nat.reduceAdd, Nat.zero_add] at this
      rw [hFr, hL, hO0] at this
      simp only [sep_emp] at this
      rw [hFr, this] <;> ac_rfl
    rw [e1, ← hQ] at h5
    refine osw_statics (osw_iff.2 ⟨ogenSt_sinv hsi, hok, fr, ?_⟩)
    unfold OAV
    exact fp_conv (by ac_rfl) h5
  refine run019 (oseg_a806 s3 S ctx (ogenSt st) false chain _ hci hm4) hT3 ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, hdm4, hrax4, hrsp4, hdf4, hrbx4, -⟩ hT4
  simp only at hpc4 hdm4 hrax4 hrsp4 hdf4 hrbx4 hT4
  subst hpc4
  rw [opcA_sp]
  have hnl' : oexA (ogenSt st) < level := by unfold oexA; split <;> assumption
  refine oexit E S ctx (ogenSt st) chain b _ level (oexA (ogenSt st)) _ s4 os' G hED hED' hl hnl'
    ?_ hsv (by rw [hrsp4, hrsp3]; exact hrsp2) (by rw [hdf4, hdf3, hdf2])
    (by rw [hrbx4, hrbx3, hrbx2, hrbx1]; exact hrbx) hrax4 hT4 (fun t h1 h2 h3 => hk os' t hst h1 h2 h3)
  unfold OBody; rw [hdm4]; exact fp_conv (by ac_rfl) hm4

end C

end Track4.Search.Othernode
