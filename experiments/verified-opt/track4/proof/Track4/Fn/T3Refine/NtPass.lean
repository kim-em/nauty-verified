import Track4.Fn.T3Refine.NcLoop
import Track4.Fn.T3Refine.NtW
import Track4.Fn.T3Refine.Finish

/-!
# The nontrivial pass `SegNtE` (K8, CT3): `.Lnt` (219) to `.Lmain` (64)

`seg_ntW` (to `.Ln_cell`), `seg_nCellKE` (the cell loop, to `.Ln_done`), `seg_nDone` (Map T back).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

variable [WellFormedLayout t3Prog]

/-- **`SegNtE`** (CT3): the nontrivial pass of `[split1, split2]`, `ntCellsE`. -/
theorem seg_ntE : SegNtE := by
  intro t P s fr d split1 split2 s' hF ha hl hT hg hsc h12 h2 hdx hsi hnt hfin
  refine eventually_trans _ _ _ _ (seg_ntW t P s fr d split1 split2 hF ha hl hT hg hsc h12 h2 hdx hsi) ?_
  rintro st ⟨hpc, fr1, ha1, hl1, hN1, hsp1, h81, h111⟩
  have hI : Nc.NcInv P (ntS P s split1 split2) :=
    ⟨hg.lab, hg.ptn32, hg.ptnLast, hg.nc.1, ⟨hsc.count, hsc.bucket, hsc.workperm,
      by have := Nc.mash_lt s.longcode (split2 - split1 + 1); simp only [ntS]; omega⟩,
      Nc.mash_lt _ _⟩
  refine Nc.ev_at hpc (eventually_trans _ _ _ _ (Nc.seg_nCellKE t P _ _ fr1 st.data (P.n + 1) 0 0 s'
    hF ha1 hl1 hN1 hsp1 hI hF.n0 (by decide) h81 h111 hnt hfin) ?_)
  rintro st2 ⟨hpc2, fr2, ha2, hl2, h122, h142, hsc2⟩
  refine Nc.ev_at hpc2 (eventually_weaken _ _ _ _ ?_ (seg_nDone t P s' fr2 st2.data ha2 hl2 h122 h142))
  rintro st3 ⟨hpc3, hT3⟩
  exact ⟨hpc3, hT3, hsc2⟩

end Track3.Refine
