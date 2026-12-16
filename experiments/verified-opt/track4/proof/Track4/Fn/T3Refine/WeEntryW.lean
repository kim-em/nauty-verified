import Track4.Fn.T3Refine.WeWalk
import Track4.Fn.T3Refine.WeEntry
import Track4.Fn.T3Refine.NtWEnd

/-!
# `t3_we`'s entry (iteration 16, WE2): from `.Lnt_window`'s `jmp t3_we`

From `WeJ` (window mode, `S_MODE = 0`, `r9 = wn`) at `t3_we` (`wA 0`): `wn = 1` to `.Lrs_w`
(`wA 15 + -4487`, `WeJ` unchanged); `wn = 2` or a nonzero interior word to `.Lnt_go`
(`wA 17 + -8253`, `wn ≠ 1`, `WeJ` with `rax`/`rcx` clobbered); otherwise (`wn ≥ 3`, `WeZero`) `S_MODE := 3`
and the walk `seg_weC` from cell 0 with fuel `n + 1`, to `NcDone`. Also `t3_pw`'s entry
`pw_entryW` (`pA 0`, mode 1, to `NcDone`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.NautyState (Region setF sepList setF_ne)
open Track4.Dense (denseProg)

attribute [local instance] L54 L72 L76 L78 L86 L90 L92 L94

set_option linter.deprecated false

variable {t : MachineData}

/-- `WeJ` survives clobbering `rax` and `rcx`. -/
theorem _root_.Track3.Refine.WeJ.regK {P : TP} {s : St} {fr : SF → Int} {wlo wn : Nat} {d d' : MachineData}
    (h : WeJ t P s fr wlo wn d) (hk : RegK [.rax, .rcx] d d') (ha : At t P s fr d') :
    WeJ t P s fr wlo wn d' :=
  ⟨⟨ha, h.b.loc, hk.v .r12 (by simp) h.b.r12, hk.v .r14 (by simp) h.b.r14⟩, h.mode,
    hk.v .rbx (by simp) h.rbx, hk.v .r13 (by simp) h.r13, hk.v .r15 (by simp) h.r15,
    hk.v .rbp (by simp) h.rbp, hk.v .r9 (by simp) h.r9⟩

set_option maxRecDepth 100000 in
/-- **`t3_we` from `.Lnt_window`** (`wA 0`, `WeJ`): `.Lrs_w` (`wn = 1`), `.Lnt_go`, or the mode-3
walk to `.Ln_done` (`NcDone`, fuel `n + 1` from cell 0). -/
theorem we_entry (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData) (s' : St)
    (hF : Fx P) (hsp : SpOk P sp) (hp : sp.pair = false) (hI : NcInv P s)
    (hJ : WeJ t P s fr sp.wlo sp.wn d)
    (h : ntCellsE P.par sp (P.n + 1) 0 0 s = some s') (hfin : s'.numcells < 2 * P.n) :
    Eventually (step1 denseProg.toExecutable) (fun st =>
      (sp.wn = 1 ∧ st.pc = wA 15 + -4487 ∧ WeJ t P s fr sp.wlo sp.wn st.data) ∨
      (st.pc = wA 17 + -8253 ∧ sp.wn ≠ 1 ∧ WeJ t P s fr sp.wlo sp.wn st.data) ∨
      NcDone t P s' st) ⟨d, wA 0⟩ := by
  have hMl := hF.Mlt
  have hw0 := hsp.wn hp
  have hwin := hsp.win
  refine eventually_trans _ _ _ _ (lift92 (we_head d sp.wn (by omega) (by omega) hJ.r9 hJ.r15)) ?_
  rintro ⟨d1, pc1⟩ ⟨hm1, hro1, hdf1, hk1, hor⟩
  simp only at hm1 hro1 hdf1 hk1 hor
  have ha1 : At t P s fr d1 := ⟨hk1.v .rsp (by simp) hJ.b.ha.rsp, hdf1.trans hJ.b.ha.df,
    hro1.trans hJ.b.ha.rom, by rw [hm1]; exact hJ.b.ha.mem, hJ.b.ha.fix⟩
  have hJ1 : WeJ t P s fr sp.wlo sp.wn d1 := hJ.regK (hk1.mono (by simp)) ha1
  rcases hor with ⟨e1, hpc, -⟩ | ⟨e2, hpc, -⟩ | ⟨h3, hpc, hcx⟩
  · subst hpc
    exact lift92 (eventually_weaken _ _ _ _ (fun st ⟨hpc2, hd2⟩ => Or.inl ⟨e1, hpc2, hd2 ▸ hJ1⟩)
      (we_rsw d1))
  · subst hpc
    exact lift92 (eventually_weaken _ _ _ _
      (fun st ⟨hpc2, hd2⟩ => Or.inr (Or.inl ⟨hpc2, by omega, hd2 ▸ hJ1⟩)) (we_go d1))
  subst hpc
  refine eventually_trans _ _ _ _ (lift92 (we_ck t P s fr sp.wlo sp.wn hF hwin (sp.wn - 1 - 1) 1 d1 rfl
    (Nat.le_refl _) (by omega) (fun k h1 h2 => absurd h2 (by omega)) ha1 hJ1.r13 hcx)) ?_
  rintro ⟨d2, pc2⟩ ⟨ha2, hk2, hro2, hdf2, hor2⟩
  simp only at ha2 hk2 hro2 hdf2 hor2
  have hJ2 : WeJ t P s fr sp.wlo sp.wn d2 := hJ1.regK hk2 ha2
  rcases hor2 with ⟨hz, hpc⟩ | ⟨-, hpc⟩
  · subst hpc
    refine eventually_trans _ _ _ _ (lift92 (we_m3 t P s fr d2 ha2)) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, ha3, h83, h113, hdi3, hk3, hro3, hdf3⟩
    simp only at hpc3 ha3 h83 h113 hdi3 hk3 hro3 hdf3
    subst hpc3
    have hw1 : sp.wn ≠ 1 := by omega
    have hN3 : MapN P sp s.ws (setF fr .mode 3) d3 := by
      refine ⟨hk3.v .r12 (by simp) hJ2.b.r12, hk3.v .r14 (by simp) hJ2.b.r14, ?_⟩
      unfold ModeRegs
      rw [if_neg (by simp [hp]), if_neg hw1]
      exact ⟨Or.inr (by simp [setF]), hk3.v .rbx (by simp) hJ2.rbx, hk3.v .r13 (by simp) hJ2.r13,
        hk3.v .r15 (by simp) hJ2.r15, hk3.v .rbp (by simp) hJ2.rbp⟩
    exact eventually_weaken _ _ _ _ (fun st h => Or.inr (Or.inr h))
      (seg_weC (P.n + 1) t P sp s (setF fr .mode 3) d3 0 0 s' hF ha3
        (by rw [setF_ne _ _ (by decide)]; exact hJ.b.loc.hint)
        (by rw [setF_ne _ _ (by decide)]; exact hJ.b.loc.maxpos) hN3 (by simp [setF]) hz hsp hI
        (by rw [hdi3, hJ.b.loc.lc, BitVec.ofInt_natCast]) hF.n0 (by decide) h83 h113 h hfin)
  · subst hpc
    exact lift92 (eventually_weaken _ _ _ _
      (fun st ⟨hpc2, hd2⟩ => Or.inr (Or.inl ⟨hpc2, by omega, hd2 ▸ hJ2⟩)) (we_go d2))

/-- **`t3_pw` from `.Lrs_p`** (`pA 0`, mode 1): `r8 = r11 = 0`, then the walk `seg_pw` from cell 0
with fuel `n + 1`, to `NcDone`. -/
theorem pw_entryW (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData) (s' : St)
    (hF : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hN : MapN P sp s.ws fr d) (hm : fr .mode = 1)
    (hsp : SpOk P sp) (hI : NcInv P s)
    (h : ntCellsE P.par sp (P.n + 1) 0 0 s = some s') (hfin : s'.numcells < 2 * P.n) :
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, pA 0⟩ := by
  refine eventually_trans _ _ _ _ (lift94 (pw_entry0 d)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, h8, h11, hk, hm1, hro, hdf⟩
  simp only at hpc h8 h11 hk hm1 hro hdf
  subst hpc
  exact seg_pw (P.n + 1) t P sp s fr d1 0 0 s' hF ⟨hk.v .rsp (by simp) ha.rsp, hdf.trans ha.df,
    hro.trans ha.rom, by rw [hm1]; exact ha.mem, ha.fix⟩ hl (RegK.mapN hk (by simp) hN) hm hsp hI
    hF.n0 (by decide) h8 h11 h hfin

end Track3.Refine.Nc
