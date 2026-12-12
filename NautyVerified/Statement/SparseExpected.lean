import NautyVerified.Statement.Expected

/-!
# The sparse harness's input and output, independently of any compiler

`sparseInput G` and `SparseEncodes G ins` (the numbers `sparse_main` reads for
the coloured sparse graph `G`) and `expectedSparse G` (the numbers it writes
when nauty computes what HexGraphIso's sparse search computes on `G`). Like
`Statement/Expected.lean`, this module depends only on HexGraphIso.
-/

namespace NautyVerified.Statement

open Hex.GraphIso

/-! ## Input -/

/-- The numbers `sparse_main` reads for `G`: `n`, the colour of each vertex,
the degree of each vertex, and the neighbour lists in vertex order (each in
`G`'s order, which is increasing). The harness lays the lists out
contiguously, so its offsets are `G`'s. -/
def sparseInput {n k : Nat} (G : Sparse.Colored n k) : List Int :=
  [(n : Int)] ++ (List.finRange n).map (fun v => ((G.coloring.cells.get v).val : Int)) ++
    (List.finRange n).map (fun v => ((G.graph.nbrs v).size : Int)) ++
    (List.finRange n).flatMap (fun v => (G.graph.nbrs v).toList.map (fun u => (u.val : Int)))

/-- The numbers `sparse_main` reads encode `G`. -/
def SparseEncodes {n k : Nat} (G : Sparse.Colored n k) (ins : List Int) : Prop :=
  ins = sparseInput G

/-! ## Output -/

/-- Row `i` of a canonical store as `sparse_main` writes it: the degree, then
the neighbours in stored order. -/
def sparseRow {n : Nat} (r : Nauty.Sparse.Rows n) (i : Nat) : List Int :=
  (r.degree i : Int) :: ((r.neighbors.extract r.offsets[i]! r.offsets[i + 1]!).toList.map
    (fun (u : Nat) => (u : Int)))

/-- What `sparse_main` writes for a final state of HexGraphIso's sparse search:
each generator it emits (`emitted`, tag 1), the canonical labelling (2), the orbits (3), the
canonical graph's rows (4) and the statistics (5), the last of which,
`errstatus`, is 0. As for `expected`, the statistics are written as the C
types hold them. -/
def sparseOutput {n : Nat} (st : Nauty.Sparse.State n) : List Int :=
  st.emitted.toList.flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) ++
  (2 :: st.canonlab.toList.map (fun (i : Nat) => (i : Int))) ++
  (3 :: st.orbits.toList.map (fun (i : Nat) => (i : Int))) ++
  (4 :: (List.range n).flatMap (sparseRow st.canong.toRows)) ++
  [5, asInt st.numorbits, asInt st.numgenerators, asLong st.numnodes,
    asLong st.numbadleaves, asInt st.maxlevel, asLong st.tctotal,
    asLong st.canupdates, 0]

/-- What `sparse_main` writes when nauty computes what HexGraphIso's sparse
search computes on `G`. -/
def expectedSparse {n k : Nat} (G : Sparse.Colored n k) : List Int :=
  sparseOutput (Nauty.Sparse.runColored G)

end NautyVerified.Statement
