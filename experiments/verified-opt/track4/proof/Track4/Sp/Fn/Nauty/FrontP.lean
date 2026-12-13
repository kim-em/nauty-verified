import Track4.Sp.Lib.NautyTop
import Track4.Sp.Fn.Search.SInv

/-!
# `nauty()`'s root: the pure facts

`SInv` (`fp_sinv_root`: the partition facts from `SparseNodeOk₀` at the root and `SRest` of the
sparse initial state, Clight `SRest.initialC`) and the root's node precondition
(`fp_nodeOk_root`, `Sp/Lib/Link`'s `sparseNodeOk_init`) at `rootSt G`.
-/

namespace Track4.Sp.Fn.NautyFront
open Track4.Fn

open Hex.GraphIso.Nauty hiding Search
open NautyVerified.Spec
open Track4.Sp.NautyState

variable {n : Nat}

theorem fp_srest_root (hn0 : 0 < n) (g : Hex.GraphIso.Nauty.Sparse.Graph n) (lab0 : Array Nat)
    (cellEnds : List Nat) :
    SRest (SearchInf.sparseInitialC g lab0 cellEnds) := by
  have hd : Hex.GraphIso.Nauty.Orbit.Descending (Array.ofFn (n := n) fun i => i.val) n :=
    ⟨by simp, fun v hv => by simp [hv]⟩
  refine
    { codesSmall := fun i hi => ⟨?_, ?_⟩
      firsttcRange := fun i hi => ⟨?_, ?_⟩
      workpermSmall := fun i hi => ?_
      samerows := Nat.zero_le _
      workpermSize := by simp [SearchInf.sparseInitialC, Sparse.initial]
      firstlabSize := by simp [SearchInf.sparseInitialC, Sparse.initial]
      canonlabSize := by simp [SearchInf.sparseInitialC, Sparse.initial]
      firstcodeSize := by simp [SearchInf.sparseInitialC, Sparse.initial]
      canoncodeSize := by simp [SearchInf.sparseInitialC, Sparse.initial]
      firsttcSize := by simp [SearchInf.sparseInitialC, Sparse.initial]
      canongSize := by simp [SearchInf.sparseInitialC, Sparse.initial, Sparse.Graph.blank]
      scalars := by simp [SearchInf.sparseInitialC, Sparse.initial]
      wsCap := rfl
      maxlevelLe := by simp [SearchInf.sparseInitialC, Sparse.initial]; omega
      numorbitsLe := Nat.le_refl _
      orbitsDesc := hd } <;>
    simp [SearchInf.sparseInitialC, Sparse.initial, hi] <;> omega

/-- The root's node precondition. -/
theorem fp_nodeOk_root {k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n) :
    sparseNodeOk G true 1 (Track4.Sp.NautyTop.rootCells G) (Track4.Sp.NautyTop.rootSt G) :=
  sparseNodeOk_init G hn0

/-- `SInv` at nauty's root state. -/
theorem fp_sinv_root {k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n)
    (hn : n < 1073741824) : SInv (Track4.Sp.NautyTop.rootSt G) :=
  have hi : n + 2 < SearchInf.nautyInfinity := by simp only [SearchInf.nautyInfinity]; omega
  SInv.of (sparseNodeOk₀_partFacts hn0 hi (fp_nodeOk_root G hn0).1.1) (fp_srest_root hn0 _ _ _)

end Track4.Sp.Fn.NautyFront
