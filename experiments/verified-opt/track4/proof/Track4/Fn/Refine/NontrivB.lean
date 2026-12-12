import Track4.Fn.Refine.NontrivA

/-!
# The nontrivial pass: a cell's tail, `L4081cb` to the cell step

After the member loop: all counts equal (`nt_e476`), or the window scan, the placement, the copy
back and `nontrivialFix` (`nt_s303`, `nt_scan_loop`, `nt_s348`, `nt_tail351`); then the cell
step `nt_cstep`. The result is matched to HexGraphIso's `nontrivialCell`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense
open Track4.NautyState (setF setF_ne)
open NautyVerified.Spec (SetRep pmin pmax pmult)
open Hex.GraphIso.Nauty (VSet RefineSt nontrivialCell cells cellEnd countsOf multOf)
open Track4.Fn.Refine1.Place (cmin cmax below scanAt)

/-- `nontrivialFix`'s fields. -/
theorem nz_fix {n : Nat} (c : Nat) (X : RefineSt n) :
    (Hex.GraphIso.Nauty.nontrivialFix c X).lab = X.lab ∧
    (Hex.GraphIso.Nauty.nontrivialFix c X).ptn = X.ptn ∧
    (Hex.GraphIso.Nauty.nontrivialFix c X).numcells = X.numcells ∧
    (Hex.GraphIso.Nauty.nontrivialFix c X).longcode = X.longcode ∧
    (Hex.GraphIso.Nauty.nontrivialFix c X).hint = X.hint ∧
    (Hex.GraphIso.Nauty.nontrivialFix c X).maxpos = X.maxpos ∧
    (Hex.GraphIso.Nauty.nontrivialFix c X).active =
      (if X.active.mem c then X.active else (X.active.insert c).erase X.maxpos) := by
  unfold Hex.GraphIso.Nauty.nontrivialFix
  by_cases h : X.active.mem c <;> simp [h]

theorem nz_mli_fr {t : MachineData} {P : RP} {V0 : BV} {cs : List Nat} {c k : Nat} {V : BV}
    {s : MachineData} (h : MLI t P V0 cs c k V s) (r : RF) (hr : nzK r = true) :
    V.fr r = V0.fr r :=
  h.fr r (by rintro rfl; simp [nzK] at hr) (by rintro rfl; simp [nzK] at hr)
    (by rintro rfl; simp [nzK] at hr) (by rintro rfl; simp [nzK] at hr)

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- **All counts equal** (`L40847f`), then the cell step. -/
theorem nz_eqc (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 R stc : RefineSt P.n) (c e : Nat) (V0 V : BV) (s0 s s1 : MachineData)
    (hF : Fixed t P ctx) (hM : NzM t P ctx W st0 R stc c e V0 s0)
    (hL : MLI t P V0 (countsOf ctx stc.lab W c e) c (e - c) V s)
    (hE : E295 P (cmin (countsOf ctx stc.lab W c e)) e s s1)
    (heq : cmin (countsOf ctx stc.lab W c e) = cmax (countsOf ctx stc.lab W c e)) :
    Eventually (step1 refineProg.toExecutable)
      (NzPost t P ctx W st0 stc c fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s1, refineProg.toExecutable.addrOf 476⟩ := by
  have hnlt := hF.nlt
  have hce := hM.ce
  have hen := hM.en
  have hlen := nt_countsOf_length ctx stc.lab W c e
  have hlast : e - c + 1 = (countsOf ctx stc.lab W c e).length := by rw [hlen]; omega
  have hhi : cmax (countsOf ctx stc.lab W c e) ≤ P.n :=
    Track4.Fn.Refine1.Place.cmax_le (by rw [← List.length_pos_iff, hlen]; omega)
      (fun o => nt_cs_le hM.C o)
  have hrsp1 : s1.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [nz_rsp hE.regs (by simp)]; exact hL.mach.rsp
  have hm1 : s1.dmem =⋆ Body P V := by rw [hE.dmem]; exact hL.mem
  have habs1 : Absent bitTbl 512 s1.dmem := by rw [hE.dmem]; exact hL.mach.absent
  have h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c := by
    rw [hL.fr .s18 (by decide) (by decide) (by decide) (by decide)]; exact hM.f18
  refine nt_e476 P V (cmax (countsOf ctx stc.lab W c e)) e c stc.longcode s1 _ hm1 habs1 hrsp1 hnlt
    hhi (by omega)
    (by rw [hL.fr .s50 (by decide) (by decide) (by decide) (by decide)]; exact hM.rep.code)
    hM.S.code h18
    (by rw [show s1.regs.rcx.toBitVec = s.regs.rcx.toBitVec from hE.regs .rcx (by simp), hL.rcx,
      NautyVerified.Spec.pmax_last hlast])
    hE.r14 fun s2 hm2 habs2 hro2 hdf2 hrk2 => ?_
  have hrsp2 : s2.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [nz_rsp hrk2 (by simp)]; exact hrsp1
  have hfin : ∀ s3 : MachineData,
      (s3.dmem =⋆ Body P { ntVe V e stc.longcode (cmax (countsOf ctx stc.lab W c e) + c) with
        fr := setF (ntVe V e stc.longcode (cmax (countsOf ctx stc.lab W c e) + c)).fr .s18
          (BitVec.ofNat 32 (e + 1)).toInt }) →
      Absent bitTbl 512 s3.dmem → s3.rom = s2.rom → s3.df = s2.df → RegK [.rax] s2 s3 →
      NzC t P W (nontrivialCell ctx P.level W c (cellEnd st0.ptn P.level c) stc)
        (cellEnd st0.ptn P.level c + 1)
        { ntVe V e stc.longcode (cmax (countsOf ctx stc.lab W c e) + c) with
          fr := setF (ntVe V e stc.longcode (cmax (countsOf ctx stc.lab W c e) + c)).fr .s18
            (BitVec.ofNat 32 (e + 1)).toInt } s3 := by
    intro s3 hm3 habs3 hro3 hdf3 hrk3
    rw [hM.eE, Track4.Fn.Refine1.Place.nontrivialCell_eqc ctx P.level W stc hce heq]
    have hrk : RegK [.rax, .rbp, .r8, .r12, .r14, .rcx] s s3 :=
      (hE.regs.mono (by simp)).trans ((hrk2.mono (by simp)).trans (hrk3.mono (by simp)))
    have hfr : ∀ r, r ≠ .s18 → r ≠ .s50 → r ≠ .s10 → r ≠ .s1c → r ≠ .s20 → r ≠ .s24 →
        (setF (ntVe V e stc.longcode (cmax (countsOf ctx stc.lab W c e) + c)).fr .s18
          (BitVec.ofNat 32 (e + 1)).toInt) r = V0.fr r := by
      intro r a b c' d f g
      simp only [ntVe, setF_ne _ _ a, setF_ne _ _ b]
      exact hL.fr r c' d f g
    have hrk13 : RegK [.rax, .rcx] s1 s3 := hrk2.trans (hrk3.mono (by simp))
    refine ⟨⟨⟨by rw [nz_rsp hrk (by simp)]; exact hL.mach.rsp,
        by rw [hdf3, hdf2, hE.df]; exact hL.mach.df,
        by rw [hro3, hro2, hE.rom]; exact hL.mach.rom, habs3⟩,
      nz_frok hM.fr fun r hr => hfr r (by rintro rfl; simp [nzK] at hr)
        (by rintro rfl; simp [nzK] at hr) (by rintro rfl; simp [nzK] at hr)
        (by rintro rfl; simp [nzK] at hr) (by rintro rfl; simp [nzK] at hr)
        (by rintro rfl; simp [nzK] at hr), hm3⟩,
      ⟨fun i hi => by show V.lab i = _; rw [hL.lab]; exact hM.rep.lab i hi,
        fun i hi => by show V.ptn i = _; rw [hL.ptn]; exact hM.rep.ptn i hi,
        by show V.nc = _; rw [hL.nc]; exact hM.rep.nc,
        by show SetRep V.aw P.M stc.active; rw [hL.aw]; exact hM.rep.act,
        by simp [ntVe, setF, heq],
        (congrArg (BitVec.ofInt 32)
          (hfr .s70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
          hM.rep.hint,
        (congrArg (BitVec.ofInt 32)
          (hfr .s98 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
          hM.rep.maxpos⟩,
      by show SetRep V.ws P.M W; rw [hL.ws]; exact hM.ws,
      by simp [setF],
      (congrArg (BitVec.ofInt 64)
        (hfr .s78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
        hM.f78,
      (congrArg (BitVec.ofInt 64)
        (hfr .sa8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
        hM.fa8,
      by rw [show s3.regs.r13.toBitVec = s.regs.r13.toBitVec from hrk .r13 (by simp)]; exact hL.r13,
      by rw [show s3.regs.r12.toBitVec = s1.regs.r12.toBitVec from hrk13 .r12 (by simp)]; exact hE.r12,
      by rw [show s3.regs.r15.toBitVec = s.regs.r15.toBitVec from hrk .r15 (by simp)]; exact hL.r15⟩
  refine nt_cstep P (ntVe V e stc.longcode (cmax (countsOf ctx stc.lab W c e) + c)) e s2 _ hm2 habs2
    hrsp2 hnlt hen (by simp [ntVe, setF])
    (fun hlt s3 hm3 habs3 hro3 hdf3 hrk3 => .done _ ⟨_, hfin s3 hm3 habs3 hro3 hdf3 hrk3,
      Or.inl ⟨rfl, by rw [hM.eE]; exact hlt⟩⟩)
    (fun hge s3 hm3 habs3 hro3 hdf3 hrk3 => .done _ ⟨_, hfin s3 hm3 habs3 hro3 hdf3 hrk3,
      Or.inr ⟨rfl, by rw [hM.eE]; exact hge⟩⟩)

end

end Track4.Fn.RefineP
