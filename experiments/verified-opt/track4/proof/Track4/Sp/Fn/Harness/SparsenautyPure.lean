import HexGraphIso.Nauty.Sparse.Graph

/-!
# The rows of a `Hex.SparseGraph`, as `sparsenauty`'s self-loop scan reads them

`sparsenauty` scans, for every vertex `i < n`, the entries `e[j]` for
`v[i] ≤ j < v[i] + d[i]` (`v[i] = offsets[i]`, `d[i] = offsets[i+1] - offsets[i]`) and sets
`digraph` if one equals `i`. `sg_row`: the row lies inside the edge array;
`sg_noloop`: no entry of row `i` is `i` (`Hex.SparseGraph.loopless`), so the scan finds nothing.
-/

namespace Track4.Sp.Fn.Harness.SN

theorem flatten_take_le {α : Type} (rows : List (List α)) (k : Nat) :
    (rows.take k).flatten.length ≤ rows.flatten.length := by
  have h := congrArg (fun l => (List.flatten l).length) (List.take_append_drop k rows)
  simp only [List.flatten_append, List.length_append] at h
  omega

theorem flatten_take_succ {α : Type} (rows : List (List α)) (i : Nat) (hi : i < rows.length) :
    (rows.take (i + 1)).flatten.length = (rows.take i).flatten.length + rows[i].length := by
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hi, Option.toList_some, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]

/-- Row `i` of a sparse graph is a range of its edge array. -/
theorem sg_row {n : Nat} (G : Hex.SparseGraph n) (i : Nat) (hi : i < n) :
    G.offsets[i]! ≤ G.offsets[i + 1]! ∧ G.offsets[i + 1]! ≤ G.neighbors.size ∧
      G.offsets.size = n + 1 := by
  obtain ⟨rows, hl, ho, hn⟩ := G.layout
  have hs : G.offsets.size = n + 1 := by rw [ho]; simp [hl]
  have e1 : G.offsets[i]! = (rows.take i).flatten.length := by
    rw [getElem!_pos _ _ (by omega)]
    simp only [ho, List.getElem_toArray]
    exact Hex.SparseGraph.get_offsetsOf rows i (by omega)
  have e2 : G.offsets[i + 1]! = (rows.take (i + 1)).flatten.length := by
    rw [getElem!_pos _ _ (by omega)]
    simp only [ho, List.getElem_toArray]
    exact Hex.SparseGraph.get_offsetsOf rows (i + 1) (by omega)
  refine ⟨?_, ?_, hs⟩
  · rw [e1, e2, flatten_take_succ rows i (by omega)]; omega
  · rw [e2, hn, List.size_toArray]; exact flatten_take_le rows (i + 1)

/-- No entry of row `i` is `i`. -/
theorem sg_noloop {n : Nat} (G : Hex.SparseGraph n) (i : Nat) (hi : i < n) (j : Nat)
    (h1 : G.offsets[i]! ≤ j) (h2 : j < G.offsets[i + 1]!) :
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j ≠ i := by
  obtain ⟨_, hle, -⟩ := sg_row G i hi
  have hj : j < G.neighbors.size := by omega
  rw [Hex.GraphIso.Nauty.Sparse.Graph.neighbor_ofGraph G j hj]
  intro he
  apply G.loopless ⟨i, hi⟩
  unfold Hex.SparseGraph.row
  have hk : j - G.offsets[i]! < (G.neighbors.extract G.offsets[i]! G.offsets[i + 1]!).size := by
    simp only [Array.size_extract]; omega
  have hm := Array.getElem_mem hk
  rw [Array.getElem_extract] at hm
  have e : G.neighbors[G.offsets[i]! + (j - G.offsets[i]!)] = ⟨i, hi⟩ := by
    apply Fin.ext
    simp only [show G.offsets[i]! + (j - G.offsets[i]!) = j by omega]
    exact he
  rw [e] at hm
  exact hm

end Track4.Sp.Fn.Harness.SN
