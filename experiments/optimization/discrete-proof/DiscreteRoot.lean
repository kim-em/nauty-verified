import HexGraphIso.Nauty.Invariant.Leaves
import HexGraphIso.Nauty.Search.Search

namespace NautyVerified.Optimization.DiscreteReference

open Hex.GraphIso Hex.GraphIso.Nauty

private theorem refineLoop_full (ctx : Ctx n) (level fuel : Nat) (st : RefineSt n)
    (full : st.numcells = n) : refineLoop ctx level fuel st = st := by
  cases fuel <;> simp [refineLoop, full]

private theorem root_leaf (g : Array (VSet n)) (lab : Array Nat) (ends : List Nat)
    (nonempty : 0 < n) (full : ends.length = n) :
    runState n g lab ends =
      let st := initial n lab ends
      let code := cleanup (mash n n)
      (.unwind 0 false,
        firstterminal 1
          { recordFirst 1 code { st with numnodes := 1 } with
            firsttc := st.firsttc.set! 1 (-1) }) := by
  have hn : n ≠ 0 := Nat.ne_of_gt nonempty
  simp only [runState, beq_iff_eq, hn, ite_false, full]
  rw [show n + 2 = (n + 1) + 1 by omega, node]
  simp (disch := rfl) [visit, refine, refineLoop_full, recordFirst, chooseTarget, initial]

/-- The full dense reference output when the starting partition has one cell
per vertex. The row formula is shared with the general leaf specification. -/
theorem run_discrete (g : Array (VSet n)) (lab : Array Nat) (ends : List Nat)
    (nonempty : 0 < n) (full : ends.length = n) :
    let state := runState n g lab ends
    let trace := runTraced n g lab ends
    state.1 = .unwind 0 false ∧
    state.2.orbits = (Array.ofFn fun i : Fin n => i.val) ∧
    trace.autos = #[] ∧ trace.emitted = #[] ∧
    trace.result = {
      canonlab := lab
      canong := Array.ofFn fun i : Fin n => leafRow { g } lab i.val
      numnodes := 1
      numorbits := n
      numgenerators := 0
      numbadleaves := 0
      maxlevel := 1
      tctotal := 0
      canupdates := 1 } ∧
    trace.bestCodes = [cleanup (mash n n)] := by
  dsimp only
  unfold runTraced
  rw [root_leaf g lab ends nonempty full]
  have rows : updatecan { g } (Array.replicate n VSet.empty) lab 0 =
      Array.ofFn (fun i : Fin n => leafRow { g } lab i.val) := by
    apply Array.ext
    · simp [size_updatecan]
    · intro i hi hj
      have h : i < n := by simpa using hj
      have e := getElem!_updatecan { g } (Array.replicate n VSet.empty) lab 0 i
      rw [getElem!_pos (updatecan { g } (Array.replicate n VSet.empty) lab 0) i hi] at e
      simpa [h] using e
  simp [finish, initial, recordFirst, firstterminal, rows, Nat.ne_of_gt nonempty]
  rw [show List.range' 0 2 = [0, 1] by decide]
  simp [getElem!_def, Array.getElem?_setIfInBounds]

end NautyVerified.Optimization.DiscreteReference
