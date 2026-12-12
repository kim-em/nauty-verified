import Track4.Fn.Search.Firstpath.LoopPure
import Track4.Lib.NautyStateSpec

/-!
# `firstpathnode0`: the child's `ActiveOk` (pure)

Verbatim ports of Clight `Proofs/Search/Node/Laws.lean`'s `card_empty_insert`, `activeOk_child`
and `sweepOkFirst_tc` (that module is not importable here), stated with the dense
`Track4.NautyState.ActiveOk` (the same definition as `Dispatch.ActiveOk`), and
`denseNodeOk_child`: the child of a first-path sweep at `tv` meets the dense node precondition.
-/

namespace Track4Sweep

open Hex.GraphIso Hex.GraphIso.Nauty NautyVerified.Spec NautyVerified.Spec.SearchInf

variable {n : Nat}

theorem card_empty_insert (v : Nat) : ((VSet.empty : VSet n).insert v).card ≤ 1 := by
  have h := VSet.card_insert_le (VSet.empty : VSet n) v
  have h0 : (VSet.empty : VSet n).card = 0 := by
    rw [VSet.card_eq_countBelow, VSet.countBelow]; simp
  omega

/-- After `breakout` at a target cell starting at `tc`, the child's active set `{tc}` is
`ActiveOk` at the next level. -/
theorem activeOk_child {κ : Type} (first : Bool) (level nc tc tv : Nat) (st : SearchState n κ)
    (htc : tc = 0 ∨ st.ptn[tc - 1]! ≤ level) :
    Track4.NautyState.ActiveOk (Hex.GraphIso.Nauty.child first level tc tv st).ptn (level + 1)
      (nc + 1) (Hex.GraphIso.Nauty.child first level tc tv st).active := by
  have hp : (Hex.GraphIso.Nauty.child first level tc tv st).ptn = st.ptn.set! tc (level + 1) := by
    cases first <;> rfl
  have ha : (Hex.GraphIso.Nauty.child first level tc tv st).active = VSet.empty.insert tc := by
    cases first <;> rfl
  rw [hp, ha]
  refine ⟨fun v hv => ?_, Nat.le_trans (card_empty_insert tc) (by omega)⟩
  rw [VSet.mem_insert, VSet.mem_empty] at hv
  simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨rfl, -⟩ := hv
  by_cases h0 : tc = 0
  · exact .inl h0
  · rcases htc with h | h
    · exact absurd h h0
    · right
      rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
      omega

/-- The target cell of a first-path sweep starts a cell. -/
theorem sweepOkFirst_tc {k : Nat} {G : Colored n k} {level nc tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n}
    (h : SweepOkFirst G level nc tc tv1 cell (some tv) st) : tc = 0 ∨ st.ptn[tc - 1]! ≤ level := by
  obtain ⟨⟨t, st₂, rfl, -, hok, ⟨len, hc, -⟩, hcur, -⟩, -⟩ := h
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

/-- **The child of a first-path sweep meets the dense node precondition.** -/
theorem denseNodeOk_child {k : Nat} {G : Colored n k} {level nc tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (hn0 : 0 < n) (h : SweepOkFirst G level nc tc tv1 cell (some tv) st) :
    Track4.NautyState.denseNodeOk G (tv == tv1) (level + 1) (nc + 1) (child true level tc tv st) :=
  ⟨sweepOkFirst_child hn0 h (Ctx.mk (Hex.GraphIso.Nauty.rowsOf G)) 100,
    activeOk_child true level nc tc tv st (sweepOkFirst_tc h)⟩

end Track4Sweep

namespace Track4Sweep

open Hex.GraphIso Hex.GraphIso.Nauty NautyVerified.Spec NautyVerified.Spec.SearchInf

/-- A node's level and cell count are at most `n`. -/
theorem nodeOk_bounds {n k : Nat} {G : Colored n k} {first : Bool} {level nc : Nat} {st : Search n}
    (h : NautyVerified.Spec.SearchInf.NodeOk G first level nc st) : level ≤ n ∧ nc ≤ n := by
  obtain ⟨⟨t, st₂, -, -, hok, -⟩, -⟩ := h
  exact ⟨level_le_of_ok hok, hok.count ▸ bcount_le _ _ _⟩

end Track4Sweep
