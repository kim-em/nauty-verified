import NautyVerified.Proofs.RefineTrivial.HexList

/-!
# One step of `refine_trivial`'s model, against the C walk

The C walk over the listed cells (`Refine/TrivialList.lean`) runs in step with the model's
`RefineTrivial.cells`: the walk's invariant holds a model state `s` with `Corr` to the
pass's state and `count` as in memory, from which `cells` finishes with the final state.
`model_single` is the step on a listed singleton, `model_cell` on a nonsingleton cell
(through `RefineTrivial.cell_sim`), `model_done` the end of the walk.
-/

namespace NautyVerified.Proofs.Refine

open NautyVerified.RefineTrivial (Par St Corr cells part split Splits split_count cell_sim part_sim)
open NautyVerified.RefineCells (upd)
open Hex.GraphIso.Nauty NautyVerified.Spec

/-- The model reads the cell end `e` from `posp`. -/
theorem model_posp {P : Par} {s : St} {c e : Nat} (hp : s.posp c = (e : Int)) (hce : c ≤ e)
    (hen : e < P.n) :
    ((c : Int) ≤ s.posp c ∧ s.posp c < P.n) ∧ (s.posp c).toNat = e := by
  rw [hp]; exact ⟨⟨by omega, by omega⟩, Int.toNat_natCast e⟩

/-- A listed singleton `c`: kept if `c = 0`, unlinked otherwise. -/
theorem model_single {P : Par} {gr : Nat → BitVec 64} {K c prev nx : Nat} {s sF : St}
    (hc : c < P.n) (hnx : s.count c = nx) (hlt : c < nx) (he : s.posp c = (c : Int))
    (h : cells P gr (K + 1) c prev s = some sF) :
    cells P gr K nx prev (if c = 0 then s else { s with count := upd s.count prev nx }) =
      some sF := by
  obtain ⟨hg, ht⟩ := model_posp (P := P) he (Nat.le_refl _) hc
  rw [NautyVerified.RefineTrivial.cells, ite_eq_left hc] at h
  simp only [hnx] at h
  rw [ite_eq_right (by omega), ite_eq_right (fun h' => h' hg), ht, ite_eq_left rfl,
    Int.toNat_natCast] at h
  exact h

/-- A nonsingleton listed cell `[c, e]`, which the C partitions into `lab'`, `c1`, `c2`. -/
theorem model_cell {n M level : Nat} {P : Par} {gr : Nat → BitVec 64} {gRow : VSet n}
    (hg : SetRep gr M gRow) {K c e prev nx : Nat} {s sF : St} {st : RefineSt n}
    (hr : Corr M s st) (hok : StOk n level st) (hnP : P.n = n) (hl : P.level = level)
    (hce : c < e) (hen : e < n) (hnx : s.count c = nx) (hlt : c < nx)
    (he : s.posp c = (e : Int))
    {lab' : Array Nat} {c1 : Nat} {c2 : Int}
    (hR : splitCellLoop gRow (e - c + 2) st.lab c e = (lab', (c1 : Int), c2))
    (h : cells P gr (K + 1) c prev s = some sF) :
    ∃ s', Corr M s' (trivialCell level gRow c e st) ∧ s'.count = s.count ∧
      s'.posp = (if Splits c e c1 c2 then upd (upd s.posp c c2) c1 e else s.posp) ∧
      (Splits c e c1 c2 →
        cells P gr K nx c1 { s' with count := upd (upd s'.count c1 nx) c c1 } = some sF) ∧
      (¬ Splits c e c1 c2 → cells P gr K nx c s' = some sF) := by
  have hcP : c < P.n := by omega
  obtain ⟨hg', ht⟩ := model_posp (P := P) he (Nat.le_of_lt hce) (by omega)
  rw [NautyVerified.RefineTrivial.cells, ite_eq_left hcP] at h
  simp only [hnx] at h
  rw [ite_eq_right (by omega), ite_eq_right (fun h' => h' hg'), ht, ite_eq_right (by omega)] at h
  obtain ⟨hr1, -, -, -, -⟩ := cell_sim (level := level) hg hr hok hce hen
  obtain ⟨q1, q2, -⟩ := part_sim hg (e - c + 2) s.lab st.lab c e hok.labSize hok.labOk hr.lab
    (by omega) (by omega)
  rw [hR] at q1 q2
  simp only at q1 q2
  generalize hr' : part gr (e - c + 2) s.lab c e = r at h hr1 q1 q2
  obtain ⟨lab1, x1, x2⟩ := r
  simp only at h hr1 q1 q2
  subst q1 q2
  rw [hl] at h
  refine ⟨_, hr1, split_count _ _ _ _ _ _, ?_, fun hs => ?_, fun hs => ?_⟩
  · rw [NautyVerified.RefineTrivial.split_posp]
    split <;> simp
  · rw [ite_eq_left hs] at h
    simpa using h
  · rw [ite_eq_right hs] at h
    exact h

/-- A listed start below `n` leaves fuel for one more cell. -/
theorem model_fuel {P : Par} {gr : Nat → BitVec 64} {K c prev : Nat} {s sF : St}
    (hc : c < P.n) (h : cells P gr K c prev s = some sF) : ∃ K', K = K' + 1 := by
  cases K with
  | zero =>
    rw [NautyVerified.RefineTrivial.cells, ite_eq_left hc] at h
    cases h
  | succ K' => exact ⟨K', rfl⟩

/-- At the end of the walk the model state is the final one. -/
theorem model_done {P : Par} {gr : Nat → BitVec 64} {K c prev : Nat} {s sF : St}
    (hc : ¬ c < P.n) (h : cells P gr K c prev s = some sF) : sF = s := by
  rw [NautyVerified.RefineTrivial.cells_ge P gr K c prev s hc] at h
  exact (Option.some.inj h).symm

end NautyVerified.Proofs.Refine
