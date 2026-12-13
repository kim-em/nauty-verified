import Track4.Fn.T3Targetcell.SegRheadA

/-!
# `SegRhead`: one step of the rows loop's head (KB)
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

variable [WellFormedLayout t3tcProg]

/-- **`.Ltc_R`, one step** (`SegRhead`). -/
theorem segRhead_ok : SegRhead := by
  intro t P s fr d v2 nnt hF ha hN hR hI
  refine eventually_trans _ _ _ _ (rh_head t P s fr d v2 nnt hF ha hN hR hI) ?_
  rintro ⟨qd, qpc⟩ (⟨h1, h2, h3, h4⟩ | ⟨hv, hpc, hA, hc⟩)
  · exact .done _ (Or.inl ⟨h1, h2, h3, h4⟩)
  · simp only at hpc
    subst hpc
    have hw := hI.wpS v2 hv
    have hst : (s.workperm v2).toNat + 1 < P.n := by omega
    refine eventually_weaken _ _ _ _ ?_ (rh_cmp t P s fr qd _ v2 nnt hF hA hN hc hst)
    rintro q (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inr (Or.inl ⟨hv, h1, h2, h3, h4⟩)
    · exact Or.inr (Or.inr ⟨hv, h1, h2, h3, h4⟩)

end Track3.Targetcell
