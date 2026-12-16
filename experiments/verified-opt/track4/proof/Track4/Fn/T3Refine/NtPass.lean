import Track4.Fn.T3Refine.NcLoop
import Track4.Fn.T3Refine.NtW
import Track4.Fn.T3Refine.NtWRsel
import Track4.Fn.T3Refine.Finish
import Track4.Fn.T3Refine.WeEntryW

/-!
# The nontrivial pass `SegNtD` (K8, CT3; iterations 12, 16): `.Lnt` to `.Lmain`, over the dense image

`seg_ntW_pre` (to `NtWMid`), then by the splitter's mode (iteration 16):
* pair (`.Lrs_p`, `rsel_p`): `v1`, `v2` in different words to `t3_pw` (`pw_entryW`, mode 1), in one
  word to `t3_m2` (`m2_start`, mode 2);
* window (`jmp t3_we`, `we_entry`): `wn = 1` to `.Lrs_w` (`rsel_w`) and `t3_m2` (mode 2); `wn = 2`
  or a nonzero interior word to `.Lnt_go` (`ntw_go`) and `.Ln_cell` (`seg_nCellKE`, mode 0); else
  `t3_we`'s mode-3 walk.
Every branch ends in `NcDone` (`.Ln_done`), then `seg_nDone` (Map T back).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg)
open Track4.NautyState (setF setF_ne)

/-- **`SegNtD`**: `SegNtE` over the dense image. -/
def SegNtD : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 split2 : Nat)
    (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s →
    split1 < split2 → split2 < P.n →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 → d.regs.rsi.toBitVec = BitVec.ofNat 64 split2 →
    ntCellsE P.par (ntSp P s split1 split2) (P.n + 1) 0 0 (ntS P s split1 split2) = some s' →
    s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = dA3 kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, dA3 kNt⟩

namespace Nc

attribute [local instance] L54 L72 L76 L78 L86 L90 L92 L94

set_option linter.deprecated false

variable {t : MachineData}

/-- From `.Lrs_p`'s / `.Lrs_w`'s exit state (`NtWB` and the mode registers) at `t3_pw` / `t3_m2`
to `NcDone` (`pw_entryW`, `m2_start`). -/
theorem nt_mode12 (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData) (s' : St)
    (hF : Fx P) (hB : NtWB t P s fr d) (hm : ModeRegs P sp s.ws fr d) (hS : SpOk P sp) (hI : NcInv P s)
    (h : ntCellsE P.par sp (P.n + 1) 0 0 s = some s') (hfin : s'.numcells < 2 * P.n) :
    (fr .mode = 1 → Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, pA 0⟩) ∧
    (fr .mode = 2 → Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, mA 0⟩) :=
  ⟨fun h1 => pw_entryW P sp s fr d s' hF hB.ha hB.loc ⟨hB.r12, hB.r14, hm⟩ h1 hS hI h hfin,
   fun h2 => m2_start t P sp s fr d s' hF hB.ha hB.loc ⟨hB.r12, hB.r14, hm⟩ h2 hS hI h hfin⟩

set_option maxRecDepth 100000 in
/-- **`.Lnt` to `.Ln_done`** (iteration 16): every mode's walk, to `NcDone`. -/
theorem seg_ntN (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (split1 split2 : Nat) (s' : St) (hx : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hT : MapT P d)
    (hg : Glob P s) (hsc : Scr P s) (h12 : split1 < split2) (h2n : split2 < P.n)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 split2)
    (hnt : ntCellsE P.par (ntSp P s split1 split2) (P.n + 1) 0 0 (ntS P s split1 split2) = some s')
    (hfin : s'.numcells < 2 * P.n) :
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, tA kNt⟩ := by
  have hM := hx.Mlt
  have hnM := hx.nM
  have hI : NcInv P (ntS P s split1 split2) :=
    ⟨hg.lab, hg.ptn32, hg.ptnLast, hg.nc.1, ⟨hsc.count, hsc.bucket, hsc.workperm,
      by have := mash_lt s.longcode (split2 - split1 + 1); simp only [ntS]; omega⟩,
      mash_lt _ _⟩
  refine eventually_trans _ _ _ _
    (lift54 (seg_ntW_pre t P s fr d split1 split2 hx ha hl hT hg hsc h12 h2n hrdx hrsi)) ?_
  rintro ⟨d1, pc1⟩ ⟨hS, fr1, hp | hw⟩
  · -- the pair: `.Lrs_p`
    obtain ⟨he, hpc, hJ⟩ := hp
    simp only at hpc
    rw [jmp_rsp] at hpc
    subst hpc
    refine eventually_trans _ _ _ _ (lift72 (rsel_p t P (ntS P s split1 split2) fr1
      (ntSp P s split1 split2).wlo (ntSp P s split1 split2).wn _ _ (by have := hS.v1; omega)
      (by have := hS.v2; omega) hM d1 hJ)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, fr2, hB, hm⟩
    have e : (⟨(ntSp P s split1 split2).wlo, (ntSp P s split1 split2).wn, true,
        (ntSp P s split1 split2).v1, (ntSp P s split1 split2).v2⟩ : Spl) = ntSp P s split1 split2 := by
      simp [ntSp, he]
    have hm' := hm
    rw [e] at hm'
    have hmd := nt_mode12 P _ _ fr2 d2 s' hx hB hm' hS hI hnt hfin
    rcases hpc2 with ⟨hne, hpc⟩ | ⟨heq, hpc⟩
    · simp only at hpc
      rw [jmp_pw] at hpc
      subst hpc
      refine hmd.1 ?_
      unfold ModeRegs at hm
      rw [if_pos rfl, if_neg hne] at hm
      exact hm.1
    · simp only at hpc
      rw [jmp_rsm2.1] at hpc
      subst hpc
      refine hmd.2 ?_
      unfold ModeRegs at hm
      rw [if_pos rfl, if_pos heq] at hm
      exact hm.1
  · -- the window: `t3_we`
    obtain ⟨hne, hpc, hJ⟩ := hw
    simp only at hpc
    rw [jmp_we] at hpc
    subst hpc
    have hpf : (ntSp P s split1 split2).pair = false := by simp [ntSp, hne]
    refine eventually_trans _ _ _ _ (we_entry P _ _ fr1 d1 s' hx hS hpf hI hJ hnt hfin) ?_
    rintro ⟨d2, pc2⟩ (⟨hw1, hpc2, hJ2⟩ | ⟨hpc2, hw1, hJ2⟩ | hD)
    · -- `wn = 1`: `.Lrs_w`, then `t3_m2`
      simp only at hpc2 hJ2
      rw [jmp_we_rsw] at hpc2
      subst hpc2
      have hW : WinJ t P (ntS P s split1 split2) fr1 (ntSp P s split1 split2).wlo d2 :=
        ⟨hJ2.b, hJ2.mode, by rw [hJ2.rbx, hw1], by rw [hJ2.r13, hw1], hJ2.rbp⟩
      refine eventually_trans _ _ _ _ (lift72 (rsel_w t P (ntS P s split1 split2) fr1
        (ntSp P s split1 split2).wlo (ntSp P s split1 split2).v1 (ntSp P s split1 split2).v2
        (by have := hS.win; omega) hM d2 hW)) ?_
      rintro ⟨d3, pc3⟩ ⟨hpc3, fr3, hB, hm⟩
      simp only at hpc3
      rw [jmp_rsm2.2] at hpc3
      subst hpc3
      have e : (⟨(ntSp P s split1 split2).wlo, 1, false,
          (ntSp P s split1 split2).v1, (ntSp P s split1 split2).v2⟩ : Spl) = ntSp P s split1 split2 := by
        rw [← hw1, ← hpf]
      have hm' := hm
      rw [e] at hm'
      refine (nt_mode12 P _ _ fr3 d3 s' hx hB hm' hS hI hnt hfin).2 ?_
      unfold ModeRegs at hm
      rw [if_neg (by simp), if_pos rfl] at hm
      exact hm.1
    · -- `.Lnt_go`, then `.Ln_cell` (mode 0)
      simp only at hpc2 hJ2
      rw [jmp_we_go] at hpc2
      subst hpc2
      have hm : ModeRegs P (ntSp P s split1 split2) (ntS P s split1 split2).ws fr1 d2 := by
        unfold ModeRegs
        rw [if_neg (by simp [hpf]), if_neg hw1]
        exact ⟨Or.inl hJ2.mode, hJ2.rbx, hJ2.r13, hJ2.r15, hJ2.rbp⟩
      refine eventually_trans _ _ _ _ (lift54 (ntw_go t P _ fr1 _ d2 hJ2.b hm)) ?_
      rintro st ⟨hpc, hB', hm', h8, h11⟩
      exact ev_at hpc (seg_nCellKE t P _ _ fr1 st.data (P.n + 1) 0 0 s' hx hB'.ha hB'.loc
        ⟨hB'.r12, hB'.r14, hm'⟩ hJ2.mode hS hI hx.n0 (by decide) h8 h11 hnt hfin)
    · exact .done _ hD

end Nc

section
attribute [local instance] L54

/-- **`SegNtD`** (CT3, iteration 16): the nontrivial pass of `[split1, split2]`, `ntCellsE`. -/
theorem seg_ntD : SegNtD := by
  intro t P s fr d split1 split2 s' hF ha hl hT hg hsc h12 h2 hdx hsi hnt hfin
  rw [← a54d kNt (by decide)]
  refine eventually_trans _ _ _ _ (Nc.seg_ntN P s fr d split1 split2 s' hF ha hl hT hg hsc h12 h2 hdx hsi
    hnt hfin) ?_
  rintro st2 ⟨hpc2, fr2, ha2, hl2, h122, h142, hsc2⟩
  refine Nc.ev_at hpc2 (eventually_weaken _ _ _ _ ?_ (lift54 (seg_nDone t P s' fr2 st2.data ha2 hl2 h122 h142)))
  rintro st3 ⟨hpc3, hT3⟩
  exact ⟨by rw [hpc3, a54d _ (by decide)], hT3, hsc2⟩

end

end Track3.Refine
