import Track4.Fn.Search.Firstpath.ChildPure

/-!
# `othernode0`: the child's dense node precondition (pure)

`sweepOkOff_tc'` (the off-path copy of `Track4Sweep.sweepOkFirst_tc`) and
`denseNodeOk_childOff`: the child of an off-path sweep at `tv` meets the dense node
precondition (`NodeOk` from `NautyVerified.Spec.SearchInf.sweepOkOff_child`, `ActiveOk` from
`Track4Sweep.activeOk_child`).
-/

namespace Track4.Search.Othernode

open Hex.GraphIso Hex.GraphIso.Nauty NautyVerified.Spec NautyVerified.Spec.SearchInf

variable {n : Nat}

/-- The target cell of an off-path sweep starts a cell. -/
theorem sweepOkOff_tc' {k : Nat} {G : Colored n k} {level nc tc tv : Nat} {cell : VSet n}
    {st : Search n}
    (h : SweepOkOff₀ G level nc tc cell (some tv) st) : tc = 0 ∨ st.ptn[tc - 1]! ≤ level := by
  obtain ⟨t, st₂, rfl, -, hok, ⟨len, hc, -⟩, hcur, -⟩ := h
  have hm := hcur tv rfl
  have hne : cell ≠ VSet.empty := fun he => by rw [he, VSet.mem_empty] at hm; cases hm
  obtain ⟨⟨-, h2, -, -⟩, -, -⟩ := hc hne
  rcases h2 with h2 | h2
  · exact .inl h2
  · right
    show (st₂.ptn.map (phi (n + 2) nautyInfinity))[tc - 1]! ≤ level
    have hl := level_le_of_ok hok
    have h2' : st₂.ptn[tc - 1]! ≤ level := h2
    rw [getElem!_map_phi (by omega), phi_ne (show st₂.ptn[tc - 1]! ≠ n + 2 by omega)]
    exact h2'

/-- **The child of an off-path sweep meets the dense node precondition.** -/
theorem denseNodeOk_childOff {k : Nat} {G : Colored n k} {level nc tc tv : Nat} {cell : VSet n}
    {st : Search n} (hn0 : 0 < n) (h : SweepOkOff G level nc tc cell (some tv) st) :
    Track4.NautyState.denseNodeOk G false (level + 1) (nc + 1) (child false level tc tv st) :=
  ⟨sweepOkOff_child hn0 h (Hex.GraphIso.Nauty.Ctx.mk (Hex.GraphIso.Nauty.rowsOf G)) 100,
    Track4Sweep.activeOk_child false level nc tc tv st (sweepOkOff_tc' h.1)⟩

/-- `child false` is `breakout` and `ADDELEMENT(fixedpts, tv)`. -/
theorem child_false_eq (level tc tv : Nat) (st : Search n) :
    ({ Track4.NautyState.brokenSt level tc tv st with
      fixedpts := (Track4.NautyState.brokenSt level tc tv st : Search n).fixedpts.insert tv } :
        Search n) = child false level tc tv st := rfl

end Track4.Search.Othernode
