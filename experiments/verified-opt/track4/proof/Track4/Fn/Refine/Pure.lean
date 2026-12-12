import Track4.Fn.Refine.Finish

/-!
# Pure facts for `refine`'s assembly

`StI` of HexGraphIso's initial state, of `stepSt` and `ntSt`, and the unfolding of
`refineNontrivial` to the nontrivial pass's `go` over `ntSt`.
-/

namespace Track4.Fn.RefineP

open Hex.GraphIso.Nauty (VSet RefineSt)

theorem pu_sti_init {P : RP} {lab ptn : Array Nat} {active : VSet P.n} {numcells : Nat}
    (h : RefineC.RefinePre P.n P.M P.level lab ptn numcells) :
    StI P (RefineC.initSt lab ptn active numcells) where
  labSize := h.labSize
  labSmall := h.labSmall
  ptnSize := h.ptnSize
  ptnSmall := h.ptnSmall
  ptnLast := h.ptnLast
  hint := h.n0
  maxpos := h.n0
  code := by show numcells < 2147483648; have := h.ncle; have := h.nlt; omega
  nc := by show numcells < 2 * P.n; have := h.ncle; have := h.n0; omega

theorem pu_sti_step {P : RP} {st : RefineSt P.n} (h : StI P st) (split1 : Nat) :
    StI P (stepSt P.level split1 st) where
  labSize := h.labSize
  labSmall := h.labSmall
  ptnSize := h.ptnSize
  ptnSmall := h.ptnSmall
  ptnLast := h.ptnLast
  hint := h.hint
  maxpos := h.maxpos
  code := by show Hex.GraphIso.Nauty.mash _ _ < _; have := mash_lt15 st.longcode
              (split1 + Hex.GraphIso.Nauty.cellEnd st.ptn P.level split1); omega
  nc := h.nc

theorem pu_sti_nt {P : RP} {st : RefineSt P.n} (h : StI P st) (split1 : Nat) :
    StI P (ntSt P.level split1 st) where
  labSize := h.labSize
  labSmall := h.labSmall
  ptnSize := h.ptnSize
  ptnSmall := h.ptnSmall
  ptnLast := h.ptnLast
  hint := h.hint
  maxpos := h.maxpos
  code := by show Hex.GraphIso.Nauty.mash _ _ < _; exact Nat.lt_of_lt_of_le (mash_lt15 _ _) (by omega)
  nc := h.nc

/-- The nontrivial branch of `refineStep` is the pass's `go` from `ntSt`. -/
theorem pu_nontrivial_eq {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level split1 : Nat)
    (st : RefineSt n) :
    Hex.GraphIso.Nauty.refineNontrivial ctx level split1
        (Hex.GraphIso.Nauty.cellEnd st.ptn level split1) (stepSt level split1 st) =
      Hex.GraphIso.Nauty.refineNontrivial.go ctx level
        (Hex.GraphIso.Nauty.worksetOf n st.lab split1 (Hex.GraphIso.Nauty.cellEnd st.ptn level split1))
        (Hex.GraphIso.Nauty.cells (ntSt level split1 st).ptn level n) (ntSt level split1 st) := by
  rfl

end Track4.Fn.RefineP
