import Track4.Fn.T3Refine.TrivPart
import Track4.Fn.T3Refine.ModelCE

/-!
# The trivial pass: the model facts the machine proof needs (`numcells` grows, the invariant)
-/

namespace Track3.Refine

/-- The facts about the model state at `.Lt_cell` that region T's code needs. -/
structure TvInv (P : TP) (s : St) : Prop where
  lab : TvLabOk P s.lab
  ptn : ∀ i < P.n, I32 (s.ptn i)
  last : s.ptn (P.n - 1) ≤ P.level
  nc : 0 ≤ s.numcells
  scr : Scr P s

theorem tv_trivSplit_nc (P : Par) (cell1 cell2 : Nat) (next c1 c2 : Int) (s : St) :
    s.numcells ≤ (trivSplit P cell1 cell2 next c1 c2 s).1.numcells := by
  unfold trivSplit
  split
  · show s.numcells ≤ (if _ then _ else _ : St).numcells
    split <;> (show s.numcells ≤ s.numcells + 1; omega)
  · exact Int.le_refl _

theorem tv_trivSplit_nc_pos (P : Par) (cell1 cell2 : Nat) (next c1 c2 : Int) (s : St)
    (h : c2 ≥ cell1 ∧ c1 ≤ cell2) :
    (trivSplit P cell1 cell2 next c1 c2 s).1.numcells = s.numcells + 1 := by
  unfold trivSplit
  rw [if_pos h]
  show (if _ then _ else _ : St).numcells = _
  split <;> rfl

theorem tv_trivCells_nc (P : Par) (v : Nat) :
    ∀ (k cell1 prev : Nat) (s s' : St), trivCells P v k cell1 prev s = some s' →
      s.numcells ≤ s'.numcells := by
  intro k
  induction k with
  | zero =>
    intro cell1 prev s s' h
    simp only [trivCells] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; subst h; exact Int.le_refl _
  | succ k ih =>
    intro cell1 prev s s' h
    simp only [trivCells] at h
    split at h
    · split at h
      · exact absurd h (by simp)
      · split at h
        · have := ih _ _ _ _ h
          split at this
          · exact this
          · exact this
        · split at h
          · exact absurd h (by simp)
          · rename_i lab c1 c2 _
            exact Int.le_trans (tv_trivSplit_nc P cell1 _ _ c1 c2 { s with lab := lab })
              (ih _ _ _ _ h)
    · simp only [Option.some.injEq] at h; subst h; exact Int.le_refl _

/-! ## CT3 (`trivSplitE`, `trivCellsE`) -/

theorem tv_trivSplitE_nc (P : Par) (cell1 cell2 : Nat) (next c1 c2 : Int) (s : St) :
    s.numcells ≤ (trivSplitE P cell1 cell2 next c1 c2 s).1.numcells := by
  unfold trivSplitE
  split
  · dsimp only
    split <;> (dsimp only; omega)
  · exact Int.le_refl _

theorem tv_trivSplitE_nc_pos (P : Par) (cell1 cell2 : Nat) (next c1 c2 : Int) (s : St)
    (h : c2 ≥ cell1 ∧ c1 ≤ cell2) :
    (trivSplitE P cell1 cell2 next c1 c2 s).1.numcells = s.numcells + 1 := by
  unfold trivSplitE
  rw [if_pos h]
  dsimp only
  split <;> rfl

theorem tv_trivCellsE_nc (P : Par) (v : Nat) :
    ∀ (k cell1 prev : Nat) (s s' : St), trivCellsE P v k cell1 prev s = some s' →
      s.numcells ≤ s'.numcells := by
  intro k
  induction k with
  | zero =>
    intro cell1 prev s s' h
    simp only [trivCellsE] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; subst h; exact Int.le_refl _
  | succ k ih =>
    intro cell1 prev s s' h
    simp only [trivCellsE] at h
    split at h
    · split at h
      · exact absurd h (by simp)
      · split at h
        · have := ih _ _ _ _ h
          split at this
          · exact this
          · exact this
        · split at h
          · exact absurd h (by simp)
          · split at h
            · exact absurd h (by simp)
            · rename_i lab c1 c2 _
              exact Int.le_trans (tv_trivSplitE_nc P cell1 _ _ c1 c2 { s with lab := lab })
                (ih _ _ _ _ h)
    · simp only [Option.some.injEq] at h; subst h; exact Int.le_refl _

end Track3.Refine
