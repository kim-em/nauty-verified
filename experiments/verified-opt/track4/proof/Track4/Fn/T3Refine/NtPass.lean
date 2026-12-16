import Track4.Fn.T3Refine.NcLoop
import Track4.Fn.T3Refine.NtW
import Track4.Fn.T3Refine.NtWRsel
import Track4.Fn.T3Refine.Finish

/-!
# The nontrivial pass `SegNtD` (K8, CT3; iteration 12): `.Lnt` to `.Lmain`, over the dense image

`seg_ntWD` (to `.Ln_cell`: `seg_ntW_pre`, then a one-word splitter's setup in `t3_rsel`,
`rsel_p` / `rsel_w`, and `.Lnt_go`), `seg_nCellKE` (the cell loop, to `.Ln_done`), `seg_nDone`
(Map T back). Since iteration 12 the pass leaves `t3_refine`'s chunk (for `t3_rsel`), so
`SegNtD` is `SegNtE`'s statement over the dense program, at `dA3`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg)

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

section
attribute [local instance] L54 L72

set_option maxRecDepth 100000 in
/-- **`.Lnt` to `.Ln_cell`** (the former `SegNtW`), over the dense image. -/
theorem seg_ntWD (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (split1 split2 : Nat) (hx : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hT : MapT P d)
    (hg : Glob P s) (hsc : Scr P s) (h12 : split1 < split2) (h2n : split2 < P.n)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 split2) :
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = tA kNCell ∧
        ∃ fr', At t P (ntS P s split1 split2) fr' st.data ∧ Loc (ntS P s split1 split2) fr' ∧
          MapN P (ntSp P s split1 split2) (ntS P s split1 split2).ws fr' st.data ∧
          SpOk P (ntSp P s split1 split2) ∧
          st.data.regs.r8.toBitVec = 0#64 ∧ st.data.regs.r11.toBitVec = 0#64)
      ⟨d, tA kNt⟩ := by
  have hM := hx.Mlt
  have hnM := hx.nM
  refine eventually_trans _ _ _ _
    (lift54 (seg_ntW_pre t P s fr d split1 split2 hx ha hl hT hg hsc h12 h2n hrdx hrsi)) ?_
  rintro ⟨d1, pc1⟩ ⟨hS, fr1, hp | hw | hw1⟩
  · -- the pair: `.Lrs_p`
    obtain ⟨he, hpc, hJ⟩ := hp
    simp only at hpc
    rw [jmp_rsp] at hpc
    subst hpc
    refine eventually_trans _ _ _ _ (lift72 (rsel_p t P (ntS P s split1 split2) fr1
      (ntSp P s split1 split2).wlo (ntSp P s split1 split2).wn _ _ (by have := hS.v1; omega)
      (by have := hS.v2; omega) hM d1 hJ)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, fr2, hB, hm⟩
    have hpc2' : pc2 = tA 308 := by
      rcases hpc2 with h | h <;> (simp only at h; rw [h]) <;> first | exact jmp_go0 | exact jmp_go1
    subst hpc2'
    have e : (⟨(ntSp P s split1 split2).wlo, (ntSp P s split1 split2).wn, true,
        (ntSp P s split1 split2).v1, (ntSp P s split1 split2).v2⟩ : Spl) = ntSp P s split1 split2 := by
      simp [ntSp, he]
    rw [e] at hm
    refine eventually_weaken _ _ _ _ ?_ (lift54 (ntw_go t P _ fr2 _ d2 hB hm))
    rintro st ⟨hpc, hB', hm', h8, h11⟩
    exact ⟨hpc, fr2, hB'.ha, hB'.loc, ⟨hB'.r12, hB'.r14, hm'⟩, hS, h8, h11⟩
  · -- the window, `wn ≠ 1`: already at `.Ln_cell`
    obtain ⟨-, -, hpc, hB, hm, h8, h11⟩ := hw
    exact .done _ ⟨hpc, fr1, hB.ha, hB.loc, ⟨hB.r12, hB.r14, hm⟩, hS, h8, h11⟩
  · -- the one-word window: `.Lrs_w`
    obtain ⟨hne, hw1, hpc, hJ⟩ := hw1
    simp only at hpc
    rw [jmp_rsw] at hpc
    subst hpc
    refine eventually_trans _ _ _ _ (lift72 (rsel_w t P (ntS P s split1 split2) fr1
      (ntSp P s split1 split2).wlo (ntSp P s split1 split2).v1 (ntSp P s split1 split2).v2
      (by have := hS.win; omega) hM d1 hJ)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, fr2, hB, hm⟩
    simp only at hpc2
    rw [jmp_go2] at hpc2
    subst hpc2
    have e : (⟨(ntSp P s split1 split2).wlo, 1, false,
        (ntSp P s split1 split2).v1, (ntSp P s split1 split2).v2⟩ : Spl) = ntSp P s split1 split2 := by
      simp only [ntSp] at hw1 ⊢; simp [hw1, hne]
    rw [e] at hm
    refine eventually_weaken _ _ _ _ ?_ (lift54 (ntw_go t P _ fr2 _ d2 hB hm))
    rintro st ⟨hpc, hB', hm', h8, h11⟩
    exact ⟨hpc, fr2, hB'.ha, hB'.loc, ⟨hB'.r12, hB'.r14, hm'⟩, hS, h8, h11⟩

/-- **`SegNtD`** (CT3): the nontrivial pass of `[split1, split2]`, `ntCellsE`. -/
theorem seg_ntD : SegNtD := by
  intro t P s fr d split1 split2 s' hF ha hl hT hg hsc h12 h2 hdx hsi hnt hfin
  rw [← a54d kNt (by decide)]
  refine eventually_trans _ _ _ _ (seg_ntWD t P s fr d split1 split2 hF ha hl hT hg hsc h12 h2 hdx hsi) ?_
  rintro st ⟨hpc, fr1, ha1, hl1, hN1, hsp1, h81, h111⟩
  have hI : Nc.NcInv P (ntS P s split1 split2) :=
    ⟨hg.lab, hg.ptn32, hg.ptnLast, hg.nc.1, ⟨hsc.count, hsc.bucket, hsc.workperm,
      by have := Nc.mash_lt s.longcode (split2 - split1 + 1); simp only [ntS]; omega⟩,
      Nc.mash_lt _ _⟩
  refine Nc.ev_at hpc (eventually_trans _ _ _ _ (Nc.seg_nCellKE t P _ _ fr1 st.data (P.n + 1) 0 0 s'
    hF ha1 hl1 hN1 hsp1 hI hF.n0 (by decide) h81 h111 hnt hfin) ?_)
  rintro st2 ⟨hpc2, fr2, ha2, hl2, h122, h142, hsc2⟩
  refine Nc.ev_at hpc2 (eventually_weaken _ _ _ _ ?_ (lift54 (seg_nDone t P s' fr2 st2.data ha2 hl2 h122 h142)))
  rintro st3 ⟨hpc3, hT3⟩
  exact ⟨by rw [hpc3, a54d _ (by decide)], hT3, hsc2⟩

end

end Track3.Refine
