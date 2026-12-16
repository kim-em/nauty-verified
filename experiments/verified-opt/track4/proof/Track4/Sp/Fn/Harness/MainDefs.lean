import Track4.Sp.Fn.Harness.SparsenautyPure
import Track4.Sp.Lib.NautyTop
import NautyVerified.Statement.SparseExpected
import Track4.Shared.Fn.Harness.MainDefs

/-!
# What the sparse `main`'s input loops read and compute (pure)

`sparse_main` reads `sparseInput G`: `n`, the colours, the degrees, the neighbour lists. Its
degree loop stores `d[i] = degree i` and `v[i]` = the running sum of the degrees, which is
`G.offsets[i]`; the edge loop stores the `nde = G.neighbors.size` neighbours.

* `colInts`, `degInts`, `nbrInts`: the three blocks of `sparseInput G` after `n`
  (`sparseInput_eq`), as functions of the index (`degInts_get`, `nbrInts_get`).
* `offsets_succ`: `offsets[i+1] = offsets[i] + degree i`; `degree_le`: degrees are at most `n`;
  `offsets_le`: `offsets[i] ≤ i n`, so `nde ≤ n²`.
* `rootPart_eq`: the sparse root partition is the dense one of `G.toDense`, so the dense
  `MainPure` lemmas (`mainLab_eq`, `mainPtn_eq`, `keyOf_*`, `maxc_*`) apply to `G.toDense`.
-/

namespace Track4.Sp.Fn.Harness.MainDefs
open Hex.GraphIso NautyVerified.Statement

/-- `degree i` of the graph as nauty sees it (`d[i]`). -/
abbrev deg {n : Nat} (G : Hex.SparseGraph n) (i : Nat) : Nat :=
  (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i

/-- The colours as `sparse_main` reads them. -/
def colInts {n k : Nat} (G : Sparse.Colored n k) : List Int :=
  (List.finRange n).map (fun v => ((G.coloring.cells.get v).val : Int))

/-- The degrees as `sparse_main` reads them. -/
def degInts {n : Nat} (G : Hex.SparseGraph n) : List Int :=
  (List.finRange n).map (fun v => ((G.nbrs v).size : Int))

/-- The neighbour lists as `sparse_main` reads them. -/
def nbrInts {n : Nat} (G : Hex.SparseGraph n) : List Int :=
  (List.finRange n).flatMap (fun v => (G.nbrs v).toList.map (fun u => (u.val : Int)))

theorem sparseInput_eq {n k : Nat} (G : Sparse.Colored n k) :
    sparseInput G = (n : Int) :: (colInts G ++ (degInts G.graph ++ nbrInts G.graph)) := by
  simp [sparseInput, colInts, degInts, nbrInts, List.append_assoc]

theorem colInts_length {n k : Nat} (G : Sparse.Colored n k) : (colInts G).length = n := by
  simp [colInts]

theorem degInts_length {n : Nat} (G : Hex.SparseGraph n) : (degInts G).length = n := by
  simp [degInts]

theorem offsets_get {n : Nat} (G : Hex.SparseGraph n) {rows : List (List (Fin n))}
    (hl : rows.length = n) (ho : G.offsets = (Hex.SparseGraph.offsetsOf rows).toArray)
    {i : Nat} (hi : i ≤ n) : G.offsets[i]! = (rows.take i).flatten.length := by
  rw [getElem!_pos _ _ (by rw [ho]; simp; omega)]
  simp only [ho, List.getElem_toArray]
  exact Hex.SparseGraph.get_offsetsOf rows i (by omega)

theorem nbrs_toList {n : Nat} (G : Hex.SparseGraph n) {rows : List (List (Fin n))}
    (hl : rows.length = n) (ho : G.offsets = (Hex.SparseGraph.offsetsOf rows).toArray)
    (hn : G.neighbors = rows.flatten.toArray) (v : Fin n) :
    (G.nbrs v).toList = rows[v.val]'(by omega) := by
  unfold Hex.SparseGraph.nbrs
  rw [ho, hn]
  exact Hex.SparseGraph.row_pack rows v.val (by omega)

/-- `degree i` is the size of row `i`. -/
theorem deg_eq {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) :
    deg G i = (G.nbrs ⟨i, hi⟩).size := by
  rw [← Hex.SparseGraph.degree_eq_size]; rfl

theorem offsets_succ {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) :
    G.offsets[i + 1]! = G.offsets[i]! + deg G i := by
  obtain ⟨h1, -, -⟩ := SN.sg_row G i hi
  simp only [deg, Hex.GraphIso.Nauty.Sparse.Graph.degree, Hex.GraphIso.Nauty.Sparse.Graph.ofGraph]
  omega

theorem pairwise_lt_length : ∀ (l : List Nat) (a b : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, a ≤ x ∧ x < b) → l.length ≤ b - a
  | [], _, _, _, _ => Nat.zero_le _
  | x :: l, a, b, hp, hb => by
    have hx := hb x (by simp)
    have ih := pairwise_lt_length l (x + 1) b (List.pairwise_cons.mp hp).2 (fun y hy =>
      ⟨(List.pairwise_cons.mp hp).1 y hy, (hb y (by simp [hy])).2⟩)
    simp only [List.length_cons]; omega

/-- A row has at most `n` entries (it is strictly increasing in `Fin n`). -/
theorem nbrs_size_le {n : Nat} (G : Hex.SparseGraph n) (v : Fin n) : (G.nbrs v).size ≤ n := by
  have hp := G.sorted v
  have h := pairwise_lt_length ((G.nbrs v).toList.map Fin.val) 0 n
    (List.pairwise_map.mpr (hp.imp (fun h => h))) (fun x hx => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx; exact ⟨Nat.zero_le _, u.isLt⟩)
  simpa using h

theorem deg_le {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) : deg G i ≤ n := by
  rw [deg_eq G hi]; exact nbrs_size_le G _

theorem offsets_le {n : Nat} (G : Hex.SparseGraph n) : ∀ i ≤ n, G.offsets[i]! ≤ i * n
  | 0, _ => by rw [Hex.SparseGraph.offset_zero]; exact Nat.zero_le _
  | i + 1, hi => by
    rw [offsets_succ G (by omega)]
    have := offsets_le G i (by omega)
    have := deg_le G (show i < n by omega)
    rw [Nat.succ_mul]; omega

theorem nde_le {n : Nat} (G : Hex.SparseGraph n) : G.neighbors.size ≤ n * n := by
  rw [← Hex.SparseGraph.offset_last]; exact offsets_le G n (Nat.le_refl _)

theorem degInts_get {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) :
    (degInts G)[i]'(by rw [degInts_length]; exact hi) = (deg G i : Int) := by
  simp [degInts, deg_eq G hi]

theorem nbrInts_eq {n : Nat} (G : Hex.SparseGraph n) :
    nbrInts G = G.neighbors.toList.map (fun u => (u.val : Int)) := by
  obtain ⟨rows, hl, ho, hn⟩ := G.layout
  have e : (List.finRange n).map (fun v => (G.nbrs v).toList) = rows := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [nbrs_toList G hl ho hn]; rfl
  unfold nbrInts
  rw [hn, List.toList_toArray, List.map_flatten, ← e, List.map_map]
  simp [List.flatMap, Function.comp_def]

theorem nbrInts_length {n : Nat} (G : Hex.SparseGraph n) :
    (nbrInts G).length = G.neighbors.size := by
  rw [nbrInts_eq]; simp

theorem nbrInts_get {n : Nat} (G : Hex.SparseGraph n) {j : Nat} (hj : j < G.neighbors.size) :
    (nbrInts G)[j]'(by rw [nbrInts_length]; exact hj) =
      ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int) := by
  simp only [nbrInts_eq, List.getElem_map, Array.getElem_toList,
    Hex.GraphIso.Nauty.Sparse.Graph.neighbor_ofGraph G j hj]

/-- The sparse root partition is the dense one of `G.toDense`. -/
theorem rootPart_eq {n k : Nat} (G : Sparse.Colored n k) :
    Track4.Sp.NautyTop.rootPart G = Hex.GraphIso.Nauty.initialPartition G.toDense :=
  Hex.GraphIso.Nauty.Sparse.initialPartition_eq G

theorem colInts_eq {n k : Nat} (G : Sparse.Colored n k) :
    colInts G = (Track4.Fn.Harness.MainDefs.colours G.toDense).map (fun c : Nat => (c : Int)) := by
  simp [colInts, Track4.Fn.Harness.MainDefs.colours, Sparse.Colored.toDense]

end Track4.Sp.Fn.Harness.MainDefs
