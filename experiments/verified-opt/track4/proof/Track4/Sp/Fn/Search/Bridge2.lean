import Track4.Sp.Fn.Search.Bridge

/-!
# `Bridge.lean`'s off-path additions (spSearchC; for `othernode0`)

* `compareCodes_with`, `compareCodes_canong`: `compareCodes` commutes with replacing the carried
  store and `order`, and keeps the store;
* `Same.compareCodes`: so it keeps `Same`;
* `sp_targetOk_compare`: `SparseTargetOk` of the policy's compared state at an off-path node
  (Clight `sparse_targetOk_node`, `first = false`).
-/

namespace Track4.Sp.NautyState

open NautyVerified.Spec NautyVerified.Spec.SearchInf
open Hex.GraphIso.Nauty hiding Search

variable {n : Nat}

theorem compareCodes_with (level code : Nat) (s : Search n) (c : Sparse.Storage n) (o : Nat) :
    compareCodes level code { s with canong := c, order := o } =
      { compareCodes level code s with canong := c, order := o } := by
  unfold Hex.GraphIso.Nauty.compareCodes
  dsimp only
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem compareCodes_canong (level code : Nat) (s : Search n) :
    (compareCodes level code s).canong = s.canong := by
  unfold Hex.GraphIso.Nauty.compareCodes
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Hex.GraphIso.Nauty.SearchState.canong,
    ite_self]

theorem Same.compareCodes {s t : Search n} (h : Same s t) (level code : Nat) :
    Same (compareCodes level code s) (compareCodes level code t) := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := h
  refine ⟨⟨c, o, compareCodes_with level code s c o⟩, ?_⟩
  rw [compareCodes_canong, compareCodes_canong]
  exact r

/-- `SparseTargetOk` of the policy's compared state at an off-path node (Clight
`sparse_targetOk_node`, `first = false`). -/
theorem sp_targetOk_compare {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SparseNodeOk₀ G false level nc st) :
    SparseTargetOk level (Sparse.visit (.ofGraph G.graph) level nc st).1
      (compareCodes level (Sparse.visit (.ofGraph G.graph) level nc st).2.1
        (Sparse.visit (.ofGraph G.graph) level nc st).2.2) := by
  obtain ⟨t, s, rfl, hlevel, hni, -⟩ := h
  have hln := sparse_level_le' hni
  rw [sparse_visit_twG t _ level nc s (by omega) (by omega)]
  have hv := hni.visit_ready hn0 hlevel
  rw [compareCodes_twG]
  exact sp_targetOk hn0 hn hlevel (hv.compare _).ready t

end Track4.Sp.NautyState
