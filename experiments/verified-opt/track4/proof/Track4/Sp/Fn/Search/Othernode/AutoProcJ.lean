import Track4.Sp.Fn.Search.Othernode.AutoProcF
import Track4.Sp.Fn.Search.Othernode.AutoFirst3

/-!
# `othernode0`: the `autoFirst` leaf in the process, part J (468 to 489)

* `otail472` (472 to 489): `fmperm` (`ofm_call`), `fmptr += 2 M` and `writeautoms = 0`
  (`oseg_oj476`: **`writeperm` 0x402d51 not reached**), the `orbjoin` arguments (`oseg_oj484`).
* `oblk_first` (468 to 489): `fmptr == worktop` (`oseg_af468`, `oseg_af703`), then `otail472`.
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

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **472 to 489** (`autoFirst`). -/
theorem otail472 (E : Env) (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (nsp : Bool) (chain : List TcNode) (b : OP → Int) (fr : NautyF → Int) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 232 ≤ E.D)
    (hED' : E.D < 2 ^ 64) (hsi : SInv st) (hok : S.Ok n) (hsz : st.autos.size ≤ 500)
    (hpi : ∀ x y, x < n → y < n → st.workperm[x]! = st.workperm[y]! → x = y)
    (hm : s.dmem =⋆ nautyR.At (bssOf S n { st with autos := autos0 st } nsp (chainHead chain) fr) ⋆
      (OAVr S ctx st (autos0 st) ⋆ (OKeep S ctx st chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))))))
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.pWP) (hrsi : s.regs.rsi.toBitVec = wsAt S.ws S.M (autos0 st).size)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hT : Tabs s)
    (hk : ∀ s', OBody E b (OSW S ctx (ofmSt st) nsp chain ⋆ (Heap ⋆ Z)) s' →
      s'.regs.rsp.toBitVec = E.a → s'.df = false → s'.regs.rdi.toBitVec = S.orbits →
      s'.regs.rsi.toBitVec = S.pWP → s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s'.regs.r15.toBitVec = S.stats →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 489⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 472⟩, os, none⟩ := by
  have hMl := hok.Mlt
  have hnl := hok.nlt
  unfold OAVr at hm
  generalize hb0 : bssOf S n { st with autos := autos0 st } nsp (chainHead chain) fr = b0 at hm
  have hm1 : s.dmem =⋆ CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (AutosAt S.ws S.M S.capD (autos0 st) ⋆ (NautilAt ⋆
      ((nautyR.At b0 ⋆ (StatsAt S.stats st false ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (SgAt S.g S.gl ctx ⋆ OKeep S ctx st chain))))))) ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z)))))) := fp_conv (by ac_rfl) hm
  refine ofm_call 472 18701 (Or.inr ⟨rfl, rfl⟩) E S st.workperm b (autos0 st) _ Z s os G hal hED
    hED' hok (autos0_size hsz) hsi.workpermSize hsi.workpermSmall hpi hm1 hrsp hdf hrdi hrsi hrcx
    hr8 hT ?_
  intro s1 hm2 hrsp1 hdf1 hrbx1 hrbp1 h121 h131 h141 _ hT1
  generalize hp : Hex.GraphIso.Nauty.fmperm st.workperm n = p at hm2
  generalize hQ : StatsAt S.stats st false ⋆ (CellsAt 4 S.pWP (arrInt st.workperm) n ⋆
      (AutosAt S.ws S.M S.capD ((autos0 st).push p) ⋆
      (NautilAt ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
      (SgAt S.g S.gl ctx ⋆ OKeep S ctx st chain)))))))) = Q
  have hm3 : s1.dmem =⋆ nautyR.At b0 ⋆ (Q ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z)))) := by
    rw [← hQ]; exact fp_conv (by ac_rfl) hm2
  refine run019 (oseg_oj476 s1 b0 _ S.M (by omega)
    (S.ws + BitVec.ofNat 64 (8 * (2 * S.M * (autos0 st).size))) (by rw [← hb0]; rfl)
    (by rw [← hb0]; rfl) (by rw [← hb0]; rfl) hm3) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hm4, hrsp2, hdf2, hrbx2, hrbp2, h122, h132, h142, -⟩ hT2
  simp only at hpc2 hm4 hrsp2 hdf2 hrbx2 hrbp2 h122 h132 h142 hT2
  subst hpc2
  have ew := wsAt_succ S.ws S.M (autos0 st).size
  simp only [wsAt] at ew
  rw [ew, ← hb0, bssOf_setF_fmptr (st := { st with autos := autos0 st }) (st' := ofmSt st)
    ((autos0 st).size + 1) (by simp) rfl] at hm4
  refine run019 (oseg_oj484 t2 _ _ n (by omega) S.orbits S.pWP S.stats rfl rfl rfl rfl hm4) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hdm3, hrdi3, hrsi3, hrdx3, hr153, hrsp3, hdf3, hrbx3, hrbp3, h123, h133,
    h143⟩ hT3
  simp only at hpc3 hdm3 hrdi3 hrsi3 hrdx3 hr153 hrsp3 hdf3 hrbx3 hrbp3 h123 h133 h143 hT3
  subst hpc3
  refine hk t3 ?_ (by rw [hrsp3, hrsp2]; exact hrsp1) (by rw [hdf3, hdf2]; exact hdf1) hrdi3 hrsi3
    hrdx3 hr153 (by rw [hrbx3, hrbx2, hrbx1]) (by rw [hrbp3, hrbp2, hrbp1])
    (by rw [h123, h122, h121]) (by rw [h133, h132, h131]) (by rw [h143, h142, h141]) hT3
  have hm6 : t2.dmem =⋆ OSW S ctx (ofmSt st) nsp chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))) := by
    refine osw_iff.2 ⟨ofmSt_sinv hsi, hok, fr, ?_⟩
    rw [← hQ, ← hp] at hm4
    unfold OAV
    exact fp_conv (by ac_rfl) hm4
  unfold OBody; rw [hdm3]; exact fp_conv (by ac_rfl) hm6

set_option maxHeartbeats 8000000 in
/-- **468 to 489** (`autoFirst`). -/
theorem oblk_first (E : Env) (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (nsp : Bool) (chain : List TcNode) (b : OP → Int) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 232 ≤ E.D)
    (hED' : E.D < 2 ^ 64)
    (hpi : ∀ x y, x < n → y < n → st.workperm[x]! = st.workperm[y]! → x = y)
    (hB : OBody E b (OSW S ctx st nsp chain ⋆ (Heap ⋆ Z)) s)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.pWP)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hT : Tabs s)
    (hk : ∀ s', OBody E b (OSW S ctx (ofmSt st) nsp chain ⋆ (Heap ⋆ Z)) s' →
      s'.regs.rsp.toBitVec = E.a → s'.df = false → s'.regs.rdi.toBitVec = S.orbits →
      s'.regs.rsi.toBitVec = S.pWP → s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s'.regs.r15.toBitVec = S.stats →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 489⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 468⟩, os, none⟩ := by
  have hm0 : s.dmem =⋆ OSW S ctx st nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))) :=
    fp_conv (by ac_rfl) hB
  obtain ⟨hsi, hok, fr, h⟩ := osw_iff.1 hm0
  have hMl := hok.Mlt
  have hsz : st.autos.size ≤ 500 := oav_autos_size h
  unfold OAV at h
  have hm1 : s.dmem =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (OAVr S ctx st st.autos ⋆ (OKeep S ctx st chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))))) := by
    unfold OAVr; exact fp_conv (by ac_rfl) h
  have tail : ∀ s', (s'.dmem =⋆ nautyR.At (bssOf S n { st with autos := autos0 st } nsp
        (chainHead chain) fr) ⋆ (OAVr S ctx st (autos0 st) ⋆ (OKeep S ctx st chain ⋆
        ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z)))))) →
      s'.regs.rsp.toBitVec = E.a → s'.df = false → s'.regs.rdi.toBitVec = S.pWP →
      s'.regs.rsi.toBitVec = wsAt S.ws S.M (autos0 st).size →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 472⟩, os, none⟩ := by
    intro s' hm' hrsp' hdf' hrdi' hrsi' hrcx' hr8' hrbx' hrbp' h12' h13' h14' hT'
    refine otail472 E S ctx st nsp chain b fr Z s' os G hal hED hED' hsi hok hsz hpi hm' hrsp'
      hdf' hrdi' hrsi' hrcx' hr8' hT' ?_
    intro s'' hB'' hrsp'' hdf'' hrdi'' hrsi'' hrdx'' hr15'' hrbx'' hrbp'' h12'' h13'' h14'' hT''
    exact hk s'' hB'' hrsp'' hdf'' hrdi'' hrsi'' hrdx'' hr15'' (by rw [hrbx'', hrbx'])
      (by rw [hrbp'', hrbp']) (by rw [h12'', h12']) (by rw [h13'', h13']) (by rw [h14'', h14'])
      hT''
  refine run019 (oseg_af468 s _ _ S.ws S.M st.autos.size hsz (by omega) hok.M1 rfl rfl hm1)
    hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hdm1, hrsp1, hdf1, hrsi1, hrcx1, -, -, hrdi1, hr81, -, hrbx1, hrbp1,
    h121, h131, h141, -⟩ hT1
  simp only at hpc1 hdm1 hrsp1 hdf1 hrsi1 hrcx1 hrdi1 hr81 hrbx1 hrbp1 h121 h131 h141 hT1
  subst hpc1
  by_cases hq : st.autos.size = 500
  · rw [_root_.if_pos hq]
    have ha : autos0 st = st.autos.pop := by unfold autos0; rw [_root_.if_pos hq]
    refine run019 (oseg_af703 s1 _ _ S.ws S.M st.autos.size (by omega) hsz (by omega) hrsi1
      (by rw [hrcx1]; exact hrcx) (by rw [hdm1]; exact hm1)) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, hrsp2, hdf2, hrsi2, hrcx2, -, hrdi2, hr82, -, hrbx2, hrbp2,
      h122, h132, h142, -⟩ hT2
    simp only at hpc2 hm2 hrsp2 hdf2 hrsi2 hrcx2 hrdi2 hr82 hrbx2 hrbp2 h122 h132 h142 hT2
    subst hpc2
    simp only [wsAt] at hm2
    rw [bssOf_setF_fmptr (st := st) (st' := { st with autos := st.autos.pop }) (st.autos.size - 1)
      (by simp) rfl] at hm2
    refine tail s2 ?_ (by rw [hrsp2, hrsp1]; exact hrsp) (by rw [hdf2, hdf1, hdf])
      (by rw [hrdi2, hrdi1]; exact hrdi) (by rw [hrsi2, ha]; simp)
      (by rw [hrcx2, hrcx1]; exact hrcx)
      (by rw [hr82, hr81]; exact hr8) (by rw [hrbx2, hrbx1]) (by rw [hrbp2, hrbp1])
      (by rw [h122, h121]) (by rw [h132, h131]) (by rw [h142, h141]) hT2
    rw [ha]
    exact oavr_mono (fun _ h => autosAt_pop h) hm2
  · rw [_root_.if_neg hq]
    have ha : autos0 st = st.autos := by unfold autos0; rw [_root_.if_neg hq]
    refine tail s1 ?_ (by rw [hrsp1]; exact hrsp) (by rw [hdf1, hdf]) (by rw [hrdi1]; exact hrdi)
      (by rw [hrsi1, ha]) (by rw [hrcx1]; exact hrcx) (by rw [hr81]; exact hr8) hrbx1 hrbp1 h121
      h131 h141 hT1
    rw [ha, hdm1, show ({ st with autos := st.autos } : Search n) = st from rfl]
    exact hm1

end C

end Track4.Sp.Search.Othernode
