import Track4.Fn.Search.Othernode.AutoProcE

/-!
# `othernode0`: the automorphism leaves in the process, part F (`autoCanon`, 760 to the return)

* `oblk_canon` (760 to 780): `fmptr == worktop` (`oseg_a760`, `oseg_a817`), then `otail765`.
* `onochg_canon` (840 to the return): the orbits did not change.
* `ochg_canon` (786 to the return): `numgenerators += 1`, `userautomproc` (`ua_call`),
  `doschreier = 0` (`oseg_uad`), the exit at 806.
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

theorem oavr_mono {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n}
    {A A' : Array (VSet n × VSet n)}
    (hA : ∀ m, AutosAt S.ws S.M S.capD A m → AutosAt S.ws S.M S.capD A' m)
    {P Q : Mem 64 → Prop} {m : Mem 64} (hm : m =⋆ P ⋆ (OAVr S ctx st A ⋆ Q)) :
    m =⋆ P ⋆ (OAVr S ctx st A' ⋆ Q) := by
  unfold OAVr at hm ⊢
  have h1 : m =⋆ AutosAt S.ws S.M S.capD A ⋆ (P ⋆ ((StatsAt S.stats st false ⋆
    (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
    (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
    (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
    (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))))) ⋆ Q)) := fp_conv (by ac_rfl) hm
  exact fp_conv (by ac_rfl) (sep_mono hA (fun _ h => h) h1)

theorem oav_autos_size {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {nsp : Bool}
    {hd : BitVec 64} {fr : NautyF → Int} {W : Nat → Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ OAV S ctx st nsp hd fr W ⋆ R) : st.autos.size ≤ 500 := by
  obtain ⟨_, _, _, _, h1, _⟩ := h
  unfold OAV at h1
  obtain ⟨_, _, _, _, _, h2⟩ := h1
  obtain ⟨_, _, _, _, _, h3⟩ := h2
  obtain ⟨_, _, _, _, _, h4⟩ := h3
  obtain ⟨_, _, _, _, _, h5⟩ := h4
  obtain ⟨_, _, _, _, _, h6⟩ := h5
  obtain ⟨_, _, _, _, _, h7⟩ := h6
  obtain ⟨_, _, _, _, _, h8⟩ := h7
  exact autosAt_size h8

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **760 to 780** (`autoCanon`). -/
theorem oblk_canon (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (nsp : Bool) (chain : List TcNode) (b : OP → Int) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 232 ≤ E.D)
    (hED' : E.D < 2 ^ 64)
    (hpi : ∀ x y, x < n → y < n → st.workperm[x]! = st.workperm[y]! → x = y)
    (hB : OBody E b (OSW S ctx st nsp chain ⋆ (Heap ⋆ Z)) s)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.pWP)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hT : Tabs s)
    (hk : ∀ s', OBody E (setF b .v08 (lo4 st.numorbits (b .v08)))
        (OSW S ctx (ofmSt st) nsp chain ⋆ (Heap ⋆ Z)) s' →
      s'.regs.rsp.toBitVec = E.a → s'.df = false → s'.regs.rdi.toBitVec = S.orbits →
      s'.regs.rsi.toBitVec = S.pWP → s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s'.regs.r15.toBitVec = S.stats →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 780⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 760⟩, os, none⟩ := by
  have hm0 : s.dmem =⋆ OSW S ctx st nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))) :=
    fp_conv (by ac_rfl) hB
  obtain ⟨hsi, hok, fr, h⟩ := osw_iff.1 hm0
  have hMl := hok.Mlt
  have hsz : st.autos.size ≤ 500 := oav_autos_size h
  unfold OAV at h
  have hm1 : s.dmem =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (OAVr S ctx st st.autos ⋆ (OKeep S st chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))))) := by
    unfold OAVr; exact fp_conv (by ac_rfl) h
  have tail : ∀ s', (s'.dmem =⋆ nautyR.At (bssOf S n { st with autos := autos0 st } nsp
        (chainHead chain) fr) ⋆ (OAVr S ctx st (autos0 st) ⋆ (OKeep S st chain ⋆
        ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z)))))) →
      s'.regs.rsp.toBitVec = E.a → s'.df = false → s'.regs.rdi.toBitVec = S.pWP →
      s'.regs.rsi.toBitVec = wsAt S.ws S.M (autos0 st).size →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 765⟩, os, none⟩ := by
    intro s' hm' hrsp' hdf' hrdi' hrsi' hrcx' hr8' hrbx' hrbp' h12' h13' h14' hT'
    refine otail765 E S ctx st nsp chain b fr Z s' os G hal hED hED' hsi hok hsz hpi hm' hrsp'
      hdf' hrdi' hrsi' hrcx' hr8' hT' ?_
    intro s'' hB'' hrsp'' hdf'' hrdi'' hrsi'' hrdx'' hr15'' hrbx'' hrbp'' h12'' h13'' h14'' hT''
    exact hk s'' hB'' hrsp'' hdf'' hrdi'' hrsi'' hrdx'' hr15'' (by rw [hrbx'', hrbx'])
      (by rw [hrbp'', hrbp']) (by rw [h12'', h12']) (by rw [h13'', h13']) (by rw [h14'', h14'])
      hT''
  refine run019 (oseg_a760 s _ _ S.ws S.M st.autos.size hsz (by omega) hok.M1 rfl rfl rfl hm1)
    hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hdm1, hrsp1, hdf1, hrsi1, hrcx1, -, -, hrdi1, hr81, -, hrbx1, hrbp1,
    h121, h131, h141, -⟩ hT1
  simp only at hpc1 hdm1 hrsp1 hdf1 hrsi1 hrcx1 hrdi1 hr81 hrbx1 hrbp1 h121 h131 h141 hT1
  subst hpc1
  by_cases hq : st.autos.size = 500
  · rw [_root_.if_pos hq]
    have ha : autos0 st = st.autos.pop := by unfold autos0; rw [_root_.if_pos hq]
    refine run019 (oseg_a817 s1 _ _ S.ws S.M st.autos.size (by omega) hsz (by omega) hrsi1 hrcx1
      (by rw [hdm1]; exact hm1)) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, hrsp2, hdf2, hrsi2, hrcx2, -, hrdi2, hr82, -, hrbx2, hrbp2,
      h122, h132, h142, -⟩ hT2
    simp only at hpc2 hm2 hrsp2 hdf2 hrsi2 hrcx2 hrdi2 hr82 hrbx2 hrbp2 h122 h132 h142 hT2
    subst hpc2
    simp only [wsAt] at hm2
    rw [bssOf_setF_fmptr (st := st) (st' := { st with autos := st.autos.pop }) (st.autos.size - 1)
      (by simp) rfl] at hm2
    refine tail s2 ?_ (by rw [hrsp2, hrsp1]; exact hrsp) (by rw [hdf2, hdf1, hdf])
      (by rw [hrdi2, hrdi1]; exact hrdi) (by rw [hrsi2, ha]; simp) (by rw [hrcx2]; exact hrcx1)
      (by rw [hr82, hr81]; exact hr8) (by rw [hrbx2, hrbx1]) (by rw [hrbp2, hrbp1])
      (by rw [h122, h121]) (by rw [h132, h131]) (by rw [h142, h141]) hT2
    rw [ha]
    exact oavr_mono (fun _ h => autosAt_pop h) hm2
  · rw [_root_.if_neg hq]
    have ha : autos0 st = st.autos := by unfold autos0; rw [_root_.if_neg hq]
    refine tail s1 ?_ (by rw [hrsp1]; exact hrsp) (by rw [hdf1, hdf]) (by rw [hrdi1]; exact hrdi)
      (by rw [hrsi1, ha]) hrcx1 (by rw [hr81]; exact hr8) hrbx1 hrbp1 h121 h131 h141 hT1
    rw [ha, hdm1, show ({ st with autos := st.autos } : Search n) = st from rfl]
    exact hm1

end C

end Track4.Search.Othernode
