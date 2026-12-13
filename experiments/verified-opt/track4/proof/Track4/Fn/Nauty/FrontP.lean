import Track4.Lib.NautyTop
import Track4.Fn.Search.SInv
import HexGraphIso.Nauty.Sparse.Root

/-!
# `nauty()`'s root: the pure facts

`SInv` (`fp_sinv_root`, verbatim port of Clight `SRest.initialC` and `SInv.root` of
`Proofs/Search/Node/InvSteps.lean`) and `ActiveOk` (`fp_activeOk_root`, verbatim port of Clight
`activeOk_root` of `Proofs/Search/Node/Spec.lean`) at `rootSt G`, so `denseNodeOk G true 1
(rootCells G) (rootSt G)`.
-/

namespace Track4.Fn.NautyFront

open Hex.GraphIso.Nauty
open NautyVerified.Spec
open Track4.NautyState

variable {n : Nat}

theorem fp_srest_root (hn0 : 0 < n) (lab0 : Array Nat) (cellEnds : List Nat) :
    SRest (SearchInf.initialC n lab0 cellEnds) := by
  have hd : Hex.GraphIso.Nauty.Orbit.Descending (Array.ofFn (n := n) fun i => i.val) n :=
    ⟨by simp, fun v hv => by simp [hv]⟩
  refine
    { codesSmall := fun i hi => ⟨?_, ?_⟩
      firsttcRange := fun i hi => ⟨?_, ?_⟩
      workpermSmall := fun i hi => ?_
      samerows := Nat.zero_le _
      workpermSize := by simp [SearchInf.initialC, initial]
      firstlabSize := by simp [SearchInf.initialC, initial]
      canonlabSize := by simp [SearchInf.initialC, initial]
      firstcodeSize := by simp [SearchInf.initialC, initial]
      canoncodeSize := by simp [SearchInf.initialC, initial]
      firsttcSize := by simp [SearchInf.initialC, initial]
      canongSize := by simp [SearchInf.initialC, initial]
      scalars := by simp [SearchInf.initialC, initial]
      wsCap := rfl
      maxlevelLe := hn0
      numorbitsLe := Nat.le_refl _
      orbitsDesc := hd } <;>
    simp [SearchInf.initialC, initial, hi] <;> omega

/-- `SInv` at nauty's root state. -/
theorem fp_sinv_root {k : Nat} (G : Hex.GraphIso.Colored n k) (hn0 : 0 < n) (hn : n < 1073741824) :
    SInv (SearchInf.initialC n (initialPartition G).1 (initialPartition G).2) :=
  have hi : n + 2 < SearchInf.nautyInfinity := by simp only [SearchInf.nautyInfinity]; omega
  SInv.of (NautyVerified.Spec.SearchInf.PartOk.facts hn0 hi (NautyVerified.Spec.SearchInf.PartOk.of_nodeOk hi (SearchInf.nodeOk_root G hn0)))
    (fp_srest_root hn0 _ _)

/-- nauty()'s initial active set, one position per cell start, is `ActiveOk` at the root. -/
theorem fp_activeOk_root {k : Nat} (G : Hex.GraphIso.Colored n k) (hn0 : 0 < n) :
    ActiveOk
      (SearchInf.initialC n (initialPartition G).1 (initialPartition G).2).ptn 1
      (initialPartition G).2.length
      (SearchInf.initialC n (initialPartition G).1 (initialPartition G).2).active := by
  have hok := Hex.GraphIso.Nauty.initial_nodeOk G hn0
  refine ⟨fun v hv => ?_, initActive_card n _⟩
  rcases hok.starts v hv with h | h
  · exact .inl h
  · right
    show (initPtn n SearchInf.nautyInfinity (initialPartition G).2)[v - 1]! ≤ 1
    have h' : (initPtn n (n + 2) (initialPartition G).2)[v - 1]! ≤ 1 := h
    rw [← SearchInf.initPtn_map (a := n + 2) (b := SearchInf.nautyInfinity) (by omega),
      SearchInf.getElem!_map_phi (by omega),
      SearchInf.phi_ne (show (initPtn n (n + 2) (initialPartition G).2)[v - 1]! ≠ n + 2 by omega)]
    exact h'

/-- The root's node precondition. -/
theorem fp_nodeOk_root {k : Nat} (G : Hex.GraphIso.Colored n k) (hn0 : 0 < n) :
    denseNodeOk G true 1 (Track4.NautyTop.rootCells G) (Track4.NautyTop.rootSt G) :=
  ⟨SearchInf.nodeOk_root G hn0, fp_activeOk_root G hn0⟩

end Track4.Fn.NautyFront
