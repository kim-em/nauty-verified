import Track4.Fn.Search.Sweep

/-!
# `firstpathnode0`'s child loop: pure facts about the sweep state

Verbatim ports of Clight `Proofs/Search/Node/FirstVertex.lean`'s `SweepOkFirst.orb_tv1`,
`SweepOkFirst.pos` and `child_true_eq` (CompCert-free; only the namespace differs), and
`SInv.brokenFirst` (`SInv.brokenSt` for a first-path sweep).
-/

namespace Track4Sweep

open Hex.GraphIso Hex.GraphIso.Nauty NautyVerified.Spec NautyVerified.Spec.SearchInf

variable {n : Nat}

/-- Before the first child, the orbit test at `tv1` passes. -/
theorem SweepOkFirst.orb_tv1 {k : Nat} {G : Colored n k} {level nc tc tv1 : Nat} {cell : VSet n}
    {st : Search n} (h : SweepOkFirst G level nc tc tv1 cell (some tv1) st) :
    (st.orbits[tv1]! == tv1) = true := by
  obtain ⟨⟨t, st₀, rfl, -, -, -, hcur, -, hph⟩, -⟩ := h
  rcases hph with ⟨-, horb, -⟩ | ⟨hpast, -⟩
  · have h1 := horb tv1 (VSet.mem_lt (hcur tv1 rfl))
    show (st₀.orbits[tv1]! == tv1) = true
    simp [h1]
  · have := hpast rfl tv1 rfl
    omega

/-- The current vertex is in the target cell, which is a cell of `lab` from `tc`. -/
theorem SweepOkFirst.pos {k : Nat} {G : Colored n k} {level nc tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (h : SweepOkFirst G level nc tc tv1 cell (some tv) st) :
    tv < n ∧ tc < n ∧ ∃ j, tc ≤ j ∧ j < n ∧ st.lab[j]! = tv := by
  obtain ⟨⟨t, st₀, rfl, -, -, htarget, hcur, -⟩, -⟩ := h
  have hm := hcur tv rfl
  obtain ⟨len, hcell, hmem⟩ := htarget
  obtain ⟨-, h2, h3⟩ := hcell (mem_ne_empty hm)
  obtain ⟨o, ho, hlo⟩ := mem_segN_iff.1 (hmem tv hm)
  exact ⟨VSet.mem_lt hm, by omega, tc + o, by omega, by omega, hlo⟩

/-- The cursor is at or past `tv1`. -/
theorem SweepOkFirst.ge_tv1 {k : Nat} {G : Colored n k} {level nc tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (h : SweepOkFirst G level nc tc tv1 cell (some tv) st) : tv1 ≤ tv := by
  obtain ⟨⟨t, st₀, rfl, -, -, -, -, -, hph⟩, -⟩ := h
  rcases hph with ⟨hc, -⟩ | ⟨hpast, -⟩
  · cases hc; exact Nat.le_refl _
  · have := hpast rfl tv rfl
    omega

theorem child_true_eq (level tc tv : Nat) (st : Search n) :
    child true level tc tv st =
      { { Track4.NautyState.brokenSt level tc tv st with fixedpts := st.fixedpts.insert tv } with
        cosetindex := tv } := by
  simp [child]

/-- `breakout` of a first-path sweep's current vertex keeps `SInv`. -/
theorem SInv.brokenFirst {k : Nat} {G : Colored n k} {level numcells tc tv1 tv : Nat}
    {cell : VSet n} {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) (ctx : Ctx n)
    (tcLevel : Nat) (hs : Track4.NautyState.SInv st)
    (h : SweepOkFirst G level numcells tc tv1 cell (some tv) st) :
    Track4.NautyState.SInv (Track4.NautyState.brokenSt level tc tv st) := by
  obtain ⟨⟨t, st₂, e, hlevel, hok, htarget, hcur, -⟩, -⟩ := h
  exact Track4.NautyState.SInv.broken hn0 hn ctx tcLevel hs e hlevel hok htarget (hcur tv rfl)

end Track4Sweep
