import NautyVerified.Proofs.Sparse.Distvals.Model
import HexGraphIso.Nauty.Sparse.Rows

/-!
# `distvals`: pure facts

`rows_ofGraph` (copied from the CompCert module `NautyVerified.Proofs.Sparse.Distvals.Search`),
`run_good` (the search keeps `Good`), and `distvals_le`: every distance is at most `n`, so after
`distvals` the `HITS` cells are still `int`-range naturals (`HitsAt`).
-/

namespace Track4.Sp.Fn.DistvalsPure

open Hex.GraphIso.Nauty.Sparse (Graph distvals)
open NautyVerified.Proofs.Sparse.Distvals

/-- Every edge of a row of `ofGraph G` ends below `n`. -/
theorem rows_ofGraph {n : Nat} (G : Hex.SparseGraph n) : Rows n (Graph.ofGraph G) := by
  intro i hi j hj
  rw [List.mem_range'_1] at hj
  have h1 : (Graph.ofGraph G).offsets[i + 1]! ≤ G.neighbors.size := G.offset_le (by omega)
  have hj' : j < G.neighbors.size := by omega
  rw [Graph.neighbor_ofGraph G j hj']
  exact (G.neighbors[j]).isLt

/-- The search keeps `Good`. -/
theorem run_good {n : Nat} {g : Graph n} (hg : Rows n g) :
    ∀ (k : Nat) (s : St), Good n s.dist s.queue s.tail → s.head ≤ s.tail →
      Good n (run g k s).dist (run g k s).queue (run g k s).tail
  | 0, _, h, _ => h
  | k + 1, s, h, hh => by
    by_cases hs : Stop n s
    · rw [run_stop hs]; exact h
    · rw [run_succ hs]
      have := Good.outer hg h hs
      exact run_good hg k _ this.1 this.2.2

/-- Every distance `distvals` computes is at most `n`. -/
theorem distvals_le {n : Nat} (G : Hex.SparseGraph n) {v0 : Nat} (hv : v0 < n) {i : Nat}
    (hi : i < n) : (distvals (Graph.ofGraph G) v0)[i]! ≤ n := by
  rw [distvals_eq]
  exact (run_good (rows_ofGraph G) n _ (good_start hv) (by simp [start])).dle hi

end Track4.Sp.Fn.DistvalsPure
