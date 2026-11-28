import NautyVerified.Proofs.Sparse.Graph

/-!
# A sparse graph's arrays from its rows

`sparse_main` reads the degrees `degs G` and then the neighbour lists
`nbrList G`, and lays them out contiguously. `offsets_eq`: `G`'s offsets
are the running sums of `degs G`; `degs_sum`: their total is the number of
neighbour entries; `nbrList_eq`: the neighbours read are `G`'s neighbour
array.
-/

namespace NautyVerified.Proofs.SparseHarness

open Hex Hex.SparseGraph

variable {n : Nat}

/-- The degrees `sparse_main` reads, vertex by vertex. -/
def degs (G : SparseGraph n) : List Nat := (List.finRange n).map fun v => (G.nbrs v).size

/-- The neighbours `sparse_main` reads, row after row. -/
def nbrList (G : SparseGraph n) : List Nat :=
  (List.finRange n).flatMap fun v => (G.nbrs v).toList.map Fin.val

theorem degs_length (G : SparseGraph n) : (degs G).length = n := by simp [degs]

/-- The layout's rows are `G`'s neighbour lists. -/
theorem rows_eq (G : SparseGraph n) {rows : List (List (Fin n))} (hlen : rows.length = n)
    (ho : G.offsets = (offsetsOf rows).toArray) (hn : G.neighbors = rows.flatten.toArray) :
    (List.finRange n).map (fun v => (G.nbrs v).toList) = rows := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_finRange, nbrs, ho, hn]
  exact row_pack rows i h2

theorem degs_rows (G : SparseGraph n) {rows : List (List (Fin n))} (hlen : rows.length = n)
    (ho : G.offsets = (offsetsOf rows).toArray) (hn : G.neighbors = rows.flatten.toArray) :
    degs G = rows.map List.length := by
  rw [← rows_eq G hlen ho hn, List.map_map]
  simp only [degs]
  apply List.map_congr_left
  intro v _
  simp

theorem offsets_eq (G : SparseGraph n) {i : Nat} (hi : i ≤ n) :
    G.offsets[i]! = ((degs G).take i).sum := by
  obtain ⟨rows, hlen, ho, hn⟩ := G.layout
  rw [degs_rows G hlen ho hn, ho, getElem!_pos _ _ (by simp; omega), List.getElem_toArray,
    get_offsetsOf rows i (by omega), List.length_flatten, List.map_take]

theorem degs_sum (G : SparseGraph n) : (degs G).sum = G.neighbors.size := by
  have h := offsets_eq G (Nat.le_refl n)
  rw [offset_last, List.take_of_length_le (by rw [degs_length]; exact Nat.le_refl n)] at h
  exact h.symm

theorem nbrList_eq (G : SparseGraph n) : nbrList G = G.neighbors.toList.map Fin.val := by
  obtain ⟨rows, hlen, ho, hn⟩ := G.layout
  have h := rows_eq G hlen ho hn
  rw [hn, List.toList_toArray]
  simp only [nbrList]
  rw [← h, List.map_flatten, List.map_map, List.flatMap]
  rfl

theorem degs_get (G : SparseGraph n) {i : Nat} (hi : i < n) :
    (degs G)[i]! = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i := by
  rw [getElem!_pos _ i (by rw [degs_length]; exact hi)]
  simp only [degs, List.getElem_map, List.getElem_finRange]
  exact (G.degree_eq_size ⟨i, hi⟩).symm

theorem sum_le_mul : ∀ (l : List Nat) (c : Nat), (∀ x ∈ l, x ≤ c) → l.sum ≤ c * l.length
  | [], _, _ => Nat.zero_le _
  | a :: t, c, h => by
    have ha := h a (List.mem_cons_self ..)
    have := sum_le_mul t c fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- A sparse graph has at most `n * n` neighbour entries: each row is sorted, so at most `n` long. -/
theorem size_le (G : SparseGraph n) : G.neighbors.size ≤ n * n := by
  rw [← degs_sum]
  have h := sum_le_mul (degs G) n fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < n := by rw [degs_length] at hi; exact hi
    have := degs_get G hi'
    rw [getElem!_pos _ i hi] at this
    rw [this]; exact NautyVerified.Proofs.Sparse.degree_lt G hi'
  rwa [degs_length] at h

theorem nbrList_length (G : SparseGraph n) : (nbrList G).length = G.neighbors.size := by
  rw [nbrList_eq]; simp

theorem nbrList_get (G : SparseGraph n) {j : Nat} (hj : j < G.neighbors.size) :
    (nbrList G)[j]! = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j := by
  rw [getElem!_pos _ j (by rw [nbrList_length]; exact hj)]
  simp [nbrList_eq, Hex.GraphIso.Nauty.Sparse.Graph.neighbor, Hex.GraphIso.Nauty.Sparse.Graph.ofGraph, hj]

theorem nbrList_lt (G : SparseGraph n) {j : Nat} (hj : j < (nbrList G).length) :
    (nbrList G)[j]! < n := by
  rw [getElem!_pos _ j hj]
  simp only [nbrList_eq, List.getElem_map, Array.getElem_toList]
  exact Fin.isLt _

end NautyVerified.Proofs.SparseHarness
