import Track4.Fn.Refine.NontrivB

/-!
# The nontrivial pass: unequal counts, `L408208` to the cell step

The window scan (`nt_s303`, `nt_scan_loop`, `nt_s348`), the placement, the copy back and
`nontrivialFix` (`nt_tail351`), then the cell step; matched to `nontrivialCell_nec`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense
open Track4.NautyState (setF setF_ne setF_self)
open NautyVerified.Spec (SetRep pmin pmax pmult)
open Hex.GraphIso.Nauty (VSet RefineSt nontrivialCell cells cellEnd countsOf multOf writeSegment
  segmentOf countValues)
open Track4.Fn.Refine1.Place (cmin cmax below scanAt members wpv cur)

theorem nz_mult_le {cs : List Nat} {y : Nat} (h : 0 < multOf cs y) : y ≤ cmax cs := by
  simp only [multOf] at h
  obtain ⟨x, hx, hxy⟩ := List.countP_pos_iff.mp h
  have : x = y := by simpa using hxy
  subst this
  exact Track4.Fn.Refine1.Place.le_cmax hx

theorem nz_seg_lt {n : Nat} {lab : Array Nat} (hok : Hex.GraphIso.Nauty.LabOk lab n)
    (hsz : lab.size = n) (c : Nat) (cs : List Nat) (q : Nat) (hq : q < n) :
    (writeSegment lab c (segmentOf lab c cs (countValues cs)))[q]! < n := by
  have hlt : ∀ k, lab[k]! < n := fun k => by
    by_cases hk : k < lab.size
    · exact hok k hk
    · rw [getElem!_neg lab k hk]; show 0 < n; omega
  have hseg : ∀ x ∈ segmentOf lab c cs (countValues cs), x < n := by
    intro x hx
    simp only [segmentOf, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, ⟨_, _, rfl⟩⟩ := hx
    exact hlt _
  have h := Hex.GraphIso.Nauty.writeSegment_ok _ lab c hok hseg
  exact h.2 q (by rw [h.1, hsz]; exact hq)

/-- The copied-back `lab` is HexGraphIso's. -/
theorem nz_cpL {n : Nat} {cs : List Nat} {lab : Array Nat} {c e : Nat} (Vp : BV) (w0 : Nat → Int)
    (hlen : cs.length = e + 1 - c) (hce : c < e) (hen : e < n) (hls : lab.size = n)
    (hwp : ∀ q, Vp.wp q = wpv cs (cmin cs) c (members lab c cs.length) n cs.length w0 q)
    (hlab : ∀ i < n, Vp.lab i = (lab[i]! : Int)) :
    ∀ i < n, cpL Vp c (e + 1 - c) i = ((writeSegment lab c (segmentOf lab c cs (countValues cs)))[i]! : Int) := by
  intro i hi
  simp only [cpL]
  by_cases h : c ≤ i ∧ i < c + (e + 1 - c)
  · rw [if_pos h, hwp]
    exact Track4.Fn.Refine1.Place.wpv_cell hlen hce hen hls w0 i h.1 (by omega)
  · rw [if_neg h, hlab i hi, Hex.GraphIso.Nauty.writeSegment_outside _ _ _ i
      (by rw [Track4.Fn.Refine1.Place.seg_len (n := n) _ _
        (by rw [← List.length_pos_iff, hlen]; omega)]; omega)]

/-- The slots the unequal-counts path keeps from the member loop's frame. -/
def nzT : RF → Bool
  | .s50 | .s70 | .s98 | .s08 | .s10 | .s1c | .s20 | .s24 => false
  | _ => true

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 16000000 in
/-- **Unequal counts**, from `L408208` to the cell step and on. -/
theorem nz_nec (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 R stc : RefineSt P.n) (c e : Nat) (V0 V : BV) (s0 s s1 : MachineData)
    (hF : Fixed t P ctx) (hM : NzM t P ctx W st0 R stc c e V0 s0) (h0n : st0.numcells < P.n)
    (hL : MLI t P V0 (countsOf ctx stc.lab W c e) c (e - c) V s)
    (hE : E295 P (cmin (countsOf ctx stc.lab W c e)) e s s1)
    (hlt : cmin (countsOf ctx stc.lab W c e) < cmax (countsOf ctx stc.lab W c e))
    (hrax : s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr8 : s1.regs.r8.toBitVec.setWidth 32 = -1#32) :
    Eventually (step1 refineProg.toExecutable)
      (NzPost t P ctx W st0 stc c fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s1, refineProg.toExecutable.addrOf 303⟩ := by
  have hnlt := hF.nlt
  have hce := hM.ce
  have hen := hM.en
  have hc : c < P.n := by omega
  have hsti := nz_sti hM.S hc h0n
  have hNC : nontrivialCell ctx P.level W c (cellEnd st0.ptn P.level c) stc =
      Hex.GraphIso.Nauty.nontrivialFix c
        { (scanAt P.level c e (countsOf ctx stc.lab W c e) stc (cmin (countsOf ctx stc.lab W c e))
            (cmax (countsOf ctx stc.lab W c e) + 1 - cmin (countsOf ctx stc.lab W c e))).2.2 with
          lab := writeSegment stc.lab c
            (segmentOf stc.lab c (countsOf ctx stc.lab W c e)
              (countValues (countsOf ctx stc.lab W c e))) } := by
    rw [hM.eE, Track4.Fn.Refine1.Place.nontrivialCell_nec ctx P.level W stc hce (Nat.ne_of_lt hlt),
      Track4.Fn.Refine1.Place.windowScan_scanAt]
  have hlen := nt_countsOf_length ctx stc.lab W c e
  have hcsn : ∀ o, (countsOf ctx stc.lab W c e)[o]! ≤ P.n := nt_cs_le hM.C
  generalize countsOf ctx stc.lab W c e = cs at hNC hM hL hE hlt hlen hcsn
  have hne : cs ≠ [] := by rw [← List.length_pos_iff, hlen]; omega
  have hA : ∀ x ∈ cs, cmin cs ≤ x := fun x hx => Track4.Fn.Refine1.Place.cmin_le hx
  have hlast : e - c + 1 = cs.length := by rw [hlen]; omega
  have hB : cmax cs ≤ P.n := Track4.Fn.Refine1.Place.cmax_le hne hcsn
  have hrsp1 : s1.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [nz_rsp hE.regs (by simp)]; exact hL.mach.rsp
  have hV0 : ∀ r, nzT r = true → V.fr r = V0.fr r := fun r hr =>
    hL.fr r (by rintro rfl; simp [nzT] at hr) (by rintro rfl; simp [nzT] at hr)
      (by rintro rfl; simp [nzT] at hr) (by rintro rfl; simp [nzT] at hr)
  refine nt_s303 P V s1 _ (by rw [hE.dmem]; exact hL.mem) (by rw [hE.dmem]; exact hL.mach.absent)
    hrsp1 (by rw [hV0 .sa0 rfl]; exact hM.fr.args.nc) fun s2 hm2 habs2 hro2 hdf2 hrk2 hrsi2 hr132 hr102 hr112 => ?_
  have hrk12 : RegK [.rax, .rbp, .r8, .r12, .r14, .rsi, .r13, .r10, .r11] s s2 :=
    (hE.regs.mono (by simp)).trans (hrk2.mono (by simp))
  have hV1 : ∀ r, nzT r = true →
      ({ V with fr := setF V.fr .s08 s1.regs.r13.toBitVec.toInt } : BV).fr r = V0.fr r := by
    intro r hr
    show setF V.fr .s08 s1.regs.r13.toBitVec.toInt r = _
    rw [setF_ne _ _ (by rintro rfl; simp [nzT] at hr)]; exact hV0 r hr
  have hSC : SCn t P { V with fr := setF V.fr .s08 s1.regs.r13.toBitVec.toInt } stc cs c e
      (cmin cs) (cmax cs) s2 :=
    ⟨hnlt, hF.nM, hF.levlt, hF.bit, by rw [hro2, hE.rom]; exact hL.mach.rom,
      by rw [nz_rsp hrk12 (by simp)]; exact hL.mach.rsp,
      by rw [show s2.regs.r12.toBitVec = s1.regs.r12.toBitVec from hrk2 .r12 (by simp)]; exact hE.r12,
      by rw [show s2.regs.rcx.toBitVec = s.regs.rcx.toBitVec from hrk12 .rcx (by simp), hL.rcx,
        NautyVerified.Spec.pmax_last hlast],
      by rw [show s2.regs.r14.toBitVec = s1.regs.r14.toBitVec from hrk2 .r14 (by simp)]; exact hE.r14,
      hr102, hr112,
      (congrArg (BitVec.ofInt 32) (hV1 .s18 rfl)).trans hM.f18,
      (congrArg (BitVec.ofInt 64) (hV1 .s60 rfl)).trans hM.fr.args.ptn,
      (congrArg (BitVec.ofInt 32) (hV1 .s58 rfl)).trans hM.fr.args.level,
      hlen, hA, hce, hen, hB, hsti, by have := hM.S.nc; omega⟩
  have hSI0 : SI P { V with fr := setF V.fr .s08 s1.regs.r13.toBitVec.toInt } cs c (cmin cs) (cmax cs) 0 c (-1) stc s2 s2
      { V with fr := setF V.fr .s08 s1.regs.r13.toBitVec.toInt } :=
    ⟨hm2, habs2, rfl, rfl, rk_refl _ _,
      by rw [Nat.add_zero, show s2.regs.rbp.toBitVec = s1.regs.rbp.toBitVec from hrk2 .rbp (by simp)]; exact hE.rbp,
      by rw [show s2.regs.rax.toBitVec = s1.regs.rax.toBitVec from hrk2 .rax (by simp)]; exact hrax,
      by rw [hrsi2, hL.fr .s50 (by decide) (by decide) (by decide) (by decide)]; exact hM.rep.code,
      by rw [show s2.regs.r8.toBitVec = s1.regs.r8.toBitVec from hrk2 .r8 (by simp), hr8]; decide,
      by rw [hr132, hL.fr .s70 (by decide) (by decide) (by decide) (by decide)]; exact hM.rep.hint,
      rfl, rfl, rfl, rfl, fun _ _ => rfl,
      by show BitVec.ofInt 32 (setF V.fr .s08 s1.regs.r13.toBitVec.toInt .s98) = _
         rw [setF_ne _ _ (by decide), hL.fr .s98 (by decide) (by decide) (by decide) (by decide)]
         exact hM.rep.maxpos,
      fun i hi => by show V.ptn i = _; rw [hL.ptn]; exact hM.rep.ptn i hi,
      by show V.nc = _; rw [hL.nc]; exact hM.rep.nc,
      by show SetRep V.aw P.M stc.active; rw [hL.aw]; exact hM.rep.act,
      hM.S.hint,
      fun y h1 h2 => by
        show V.bk y = _
        rw [hL.bk y (by rw [NautyVerified.Spec.pmin_last hlast]; omega)
          (by rw [NautyVerified.Spec.pmax_last hlast]; omega), NautyVerified.Spec.pmult_last hlast],
      fun y h1 h2 => absurd h2 (by omega)⟩
  refine nt_scan_loop hSC _ ?_ (cmax cs + 1 - (cmin cs + 0)) 0 c (-1) stc s2
    { V with fr := setF V.fr .s08 s1.regs.r13.toBitVec.toInt } rfl (by omega)
    (Track4.Fn.Refine1.Place.scanAt_zero P.level c e cs stc (cmin cs)) hSI0
  intro s3 V3 a' mc' S'' hscan hSI
  rw [hscan] at hNC
  have hsb := Track4.Fn.Refine1.Place.scanAt_sb P.level c e cs stc hen hA hlen
    (by have := hM.S.code; omega) hM.S.maxpos (cmax cs + 1 - cmin cs)
  rw [hscan] at hsb
  have hrsp3 : s3.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [nz_rsp hSI.regs (by simp)]; exact hSC.rsp
  refine nt_s348 P V3 S''.longcode S''.hint s3 _ hSI.mem hSI.abs hrsp3 hSI.rsi hSI.r13
    fun s4 hm4 habs4 hro4 hdf4 hrk4 hr134 => ?_
  have hV4 : ∀ r, nzT r = true →
      ({ V3 with fr := setF (setF V3.fr .s50 (BitVec.ofNat 64 S''.longcode).toInt) .s70 (BitVec.ofNat 32 S''.hint).toInt } : BV).fr r = V0.fr r := by
    intro r hr
    show setF (setF V3.fr .s50 (BitVec.ofNat 64 S''.longcode).toInt) .s70 (BitVec.ofNat 32 S''.hint).toInt r = _
    rw [setF_ne _ _ (by rintro rfl; simp [nzT] at hr), setF_ne _ _ (by rintro rfl; simp [nzT] at hr),
      hSI.fr r (by rintro rfl; simp [nzT] at hr)]
    exact hV1 r hr
  have hr13 : s4.regs.r13.toBitVec = P.pS := by
    rw [hr134, hSI.fr .s08 (by decide)]
    show BitVec.ofInt 64 (setF V.fr .s08 s1.regs.r13.toBitVec.toInt .s08) = _
    rw [setF_self, BitVec.ofInt_toInt,
      show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from hE.regs .r13 (by simp)]
    exact hL.r13
  have hrk34 : RegK [.rax, .rbx, .rdx, .rdi, .rsi, .r8, .r9, .r13, .rbp] s2 s4 :=
    hSI.regs.trans (hrk4.mono (by simp))
  have hrsp4 : s4.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [nz_rsp hrk4 (by simp)]; exact hrsp3
  have hseglt := nz_seg_lt hM.S.ok.labOk hsti.labSize c cs
  refine nt_tail351 t P _ S''.active cs (members stc.lab c cs.length) c e S''.maxpos s4 _ hm4 habs4
    hrsp4 hnlt hF.nM hF.bit (by rw [hro4, hSI.rom]; exact hSC.rom) hce hen hsb.maxpos hlen hcsn
    (fun o ho => by
      show V3.cnt (c + o) = _
      rw [hSI.cnt]; exact hL.cnt o (by omega))
    (fun o ho => by
      show V3.lab (c + o) = _
      rw [hSI.lab]
      show V.lab (c + o) = _
      rw [hL.lab, hM.rep.lab (c + o) (by omega), Track4.Fn.Refine1.Place.members_get _ _ _ _ ho])
    (fun o ho => by
      rw [Track4.Fn.Refine1.Place.members_get _ _ _ _ ho]; exact hsti.labSmall _ (by omega))
    (fun y h1 h2 => by
      have hy := nz_mult_le h2
      show V3.bk y = _
      rw [hSI.bkLo y h1 (by omega) h2, Track4.Fn.Refine1.Place.cur_zero hA h1, if_neg (by omega)])
    (fun q h1 h2 => ⟨_, Track4.Fn.Refine1.Place.wpv_cell hlen hce hen hsti.labSize _ q h1 h2,
      by have := hseglt q (by omega); omega⟩)
    ((congrArg (BitVec.ofInt 32) (hV4 .s18 rfl)).trans hM.f18)
    ((congrArg (BitVec.ofInt 32) (hV4 .s5c rfl)).trans hM.f5c)
    ((congrArg (BitVec.ofInt 64) (hV4 .s68 rfl)).trans hM.f68)
    ((congrArg (BitVec.ofInt 64) (hV4 .s78 rfl)).trans hM.f78)
    ((congrArg (BitVec.ofInt 64) (hV4 .s48 rfl)).trans hM.fr.args.lab)
    ((congrArg (BitVec.ofInt 64) (hV4 .s80 rfl)).trans hM.fr.args.cnt)
    ((congrArg (BitVec.ofInt 64) (hV4 .s90 rfl)).trans hM.f90)
    ((congrArg (BitVec.ofInt 64) (hV4 .s88 rfl)).trans hM.f88)
    ((congrArg (BitVec.ofInt 32) (hV4 .s9c rfl)).trans hM.f9c)
    ((congrArg (BitVec.ofInt 64) (hV4 .s40 rfl)).trans hM.f40)
    (by
      show BitVec.ofInt 32 (setF (setF V3.fr .s50 (BitVec.ofNat 64 S''.longcode).toInt) .s70 (BitVec.ofNat 32 S''.hint).toInt .s98) = _
      rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hSI.s98)
    (by rw [show s4.regs.r14.toBitVec = s2.regs.r14.toBitVec from hrk34 .r14 (by simp)]; exact hSC.r14)
    (by rw [show s4.regs.r12.toBitVec = s2.regs.r12.toBitVec from hrk34 .r12 (by simp)]; exact hSC.r12)
    hSI.aw ?_
  intro s5 Vp aw hm5 habs5 hro5 hdf5 hrk5 hwp5 hfr5 hlab5 hptn5 hnc5 hcnt5 hws5 haw5
  have hrsp5 : s5.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [nz_rsp hrk5 (by simp)]; exact hrsp4
  obtain ⟨fl, fp, fn, fc, fh, fm, fa⟩ := nz_fix c { S'' with lab := writeSegment stc.lab c (segmentOf stc.lab c cs (countValues cs)) }
  have hfin : ∀ s6 : MachineData,
      (s6.dmem =⋆ Body P { Vp with lab := cpL Vp c (e + 1 - c), aw := aw, fr := setF (setF Vp.fr .s18 (BitVec.ofNat 32 e).toInt) .s18 (BitVec.ofNat 32 (e + 1)).toInt }) →
      Absent bitTbl 512 s6.dmem → s6.rom = s5.rom → s6.df = s5.df → RegK [.rax] s5 s6 →
      NzC t P W (nontrivialCell ctx P.level W c (cellEnd st0.ptn P.level c) stc)
        (cellEnd st0.ptn P.level c + 1)
        { Vp with lab := cpL Vp c (e + 1 - c), aw := aw, fr := setF (setF Vp.fr .s18 (BitVec.ofNat 32 e).toInt) .s18 (BitVec.ofNat 32 (e + 1)).toInt } s6 := by
    intro s6 hm6 habs6 hro6 hdf6 hrk6
    rw [hNC, hM.eE]
    have hV6 : ∀ r, nzT r = true → r ≠ .s18 →
        (setF (setF Vp.fr .s18 (BitVec.ofNat 32 e).toInt) .s18 (BitVec.ofNat 32 (e + 1)).toInt) r =
          V0.fr r := by
      intro r hr h18
      rw [setF_ne _ _ h18, setF_ne _ _ h18, hfr5]; exact hV4 r hr
    have hV3 : ∀ r, r ≠ .s18 → r ≠ .s50 → r ≠ .s70 →
        (setF (setF Vp.fr .s18 (BitVec.ofNat 32 e).toInt) .s18 (BitVec.ofNat 32 (e + 1)).toInt) r =
          V3.fr r := by
      intro r a b c'
      rw [setF_ne _ _ a, setF_ne _ _ a, hfr5]
      show setF (setF V3.fr .s50 (BitVec.ofNat 64 S''.longcode).toInt) .s70 (BitVec.ofNat 32 S''.hint).toInt r = _
      rw [setF_ne _ _ c', setF_ne _ _ b]
    have hrk : RegK [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
        .r14] s s6 :=
      (hrk12.mono (by simp)).trans ((hrk34.mono (by simp)).trans
        ((hrk5.mono (by simp)).trans (hrk6.mono (by simp))))
    have hrk46 : RegK tlK s4 s6 := hrk5.trans (hrk6.mono (by simp))
    refine ⟨⟨⟨by rw [nz_rsp hrk (by simp)]; exact hL.mach.rsp,
        by rw [hdf6, hdf5, hdf4, hSI.df, hdf2, hE.df]; exact hL.mach.df,
        by rw [hro6, hro5, hro4, hSI.rom, hro2, hE.rom]; exact hL.mach.rom, habs6⟩,
      nz_frok hM.fr fun r hr => hV6 r (by cases r <;> simp_all [nzK, nzT])
        (by rintro rfl; simp [nzK] at hr), hm6⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      by simp [setF], (congrArg (BitVec.ofInt 64) (hV6 .s78 rfl (by decide))).trans hM.f78,
      (congrArg (BitVec.ofInt 64) (hV6 .sa8 rfl (by decide))).trans hM.fa8,
      by rw [show s6.regs.r13.toBitVec = s4.regs.r13.toBitVec from hrk46 .r13 (by simp)]; exact hr13,
      by rw [show s6.regs.r12.toBitVec = s4.regs.r12.toBitVec from hrk46 .r12 (by simp),
        show s4.regs.r12.toBitVec = s2.regs.r12.toBitVec from hrk34 .r12 (by simp)]; exact hSC.r12,
      by rw [show s6.regs.r15.toBitVec = s.regs.r15.toBitVec from hrk .r15 (by simp)]; exact hL.r15⟩
    · intro i hi
      rw [fl]
      exact nz_cpL Vp _ hlen hce hen hsti.labSize hwp5 (fun i hi => by
        rw [hlab5]; show V3.lab i = _; rw [hSI.lab]; show V.lab i = _; rw [hL.lab]
        exact hM.rep.lab i hi) i hi
    · intro i hi
      rw [fp]; show Vp.ptn i = _; rw [hptn5]; exact hSI.ptn i hi
    · rw [fn]; show Vp.nc = _; rw [hnc5]; exact hSI.nc
    · rw [fa]; exact haw5
    · rw [fc]
      show BitVec.ofInt 64 ((setF (setF Vp.fr .s18 (BitVec.ofNat 32 e).toInt) .s18 (BitVec.ofNat 32 (e + 1)).toInt) .s50) = _
      rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), hfr5]
      show BitVec.ofInt 64 (setF (setF V3.fr .s50 (BitVec.ofNat 64 S''.longcode).toInt) .s70 (BitVec.ofNat 32 S''.hint).toInt .s50) = _
      rw [setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt]
    · rw [fh]
      show BitVec.ofInt 32 ((setF (setF Vp.fr .s18 (BitVec.ofNat 32 e).toInt) .s18 (BitVec.ofNat 32 (e + 1)).toInt) .s70) = _
      rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), hfr5]
      show BitVec.ofInt 32 (setF (setF V3.fr .s50 (BitVec.ofNat 64 S''.longcode).toInt) .s70 (BitVec.ofNat 32 S''.hint).toInt .s70) = _
      rw [setF_self, BitVec.ofInt_toInt]
    · rw [fm]
      exact (congrArg (BitVec.ofInt 32) (hV3 .s98 (by decide) (by decide) (by decide))).trans hSI.s98
    · show SetRep Vp.ws P.M W
      rw [hws5]; show SetRep V3.ws P.M W; rw [hSI.ws]; show SetRep V.ws P.M W; rw [hL.ws]
      exact hM.ws
  refine nt_cstep P { Vp with lab := cpL Vp c (e + 1 - c), aw := aw, fr := setF Vp.fr .s18 (BitVec.ofNat 32 e).toInt } e s5 _ hm5 habs5 hrsp5 hnlt hen
    (by simp [setF])
    (fun hlt' s6 hm6 habs6 hro6 hdf6 hrk6 => .done _ ⟨_, hfin s6 hm6 habs6 hro6 hdf6 hrk6,
      Or.inl ⟨rfl, by rw [hM.eE]; exact hlt'⟩⟩)
    (fun hge s6 hm6 habs6 hro6 hdf6 hrk6 => .done _ ⟨_, hfin s6 hm6 habs6 hro6 hdf6 hrk6,
      Or.inr ⟨rfl, by rw [hM.eE]; exact hge⟩⟩)

end

end Track4.Fn.RefineP
