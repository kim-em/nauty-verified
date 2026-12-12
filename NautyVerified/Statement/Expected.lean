import HexGraphIso

/-!
# The dense harness's input and output, independently of any compiler

`maxN` (the vertex bound), `Encodes G ins` (the numbers `dense_main` reads
encode the coloured graph `G`) and `expected G` (the numbers it writes when
nauty computes what HexGraphIso's search computes on `G`). This module depends
only on HexGraphIso, so that theorems about other artifacts of the same
harness (track 4's linked ELF, checked with Kraken) state the same
specification as the CompCert4Lean theorem.
-/

namespace NautyVerified.Statement

open Hex.GraphIso

/-- The largest number of vertices covered. nauty's internal arithmetic is in
`int`; this bound keeps every product it forms (`m * n`, `2 * 500 * m`, the
refinement's hash sums) far from overflow. -/
def maxN : Nat := 65536

/-! ## Input -/

/-- The numbers `dense_main` reads encode `G`: `n`, the colour of each vertex,
the number of edges, and each edge as its two (distinct) endpoints. Every edge
of `G` appears exactly once, in one orientation. -/
def Encodes {n k : Nat} (G : Colored n k) (ins : List Int) : Prop :=
  ∃ es : List (Fin n × Fin n),
    ins = [(n : Int)] ++ (List.finRange n).map (fun v => ((G.coloring.cells.get v).val : Int)) ++
      [(es.length : Int)] ++ es.flatMap (fun e => [(e.1.val : Int), (e.2.val : Int)]) ∧
    es.Nodup ∧ (∀ u v, (u, v) ∈ es → (v, u) ∉ es) ∧
    (∀ e ∈ es, e.1 ≠ e.2) ∧
    ∀ u v : Fin n, G.graph.adj u v = true ↔ ((u, v) ∈ es ∨ (v, u) ∈ es)

/-! ## Output -/

/-- nauty's setwords of a row: word `w` holds vertices `64 w .. 64 w + 63`,
most significant bit first, as a signed `long`. -/
def rowWords {n : Nat} (m : Nat) (s : Nauty.VSet n) : List Int :=
  (List.range m).map fun w =>
    (BitVec.ofNat 64 ((List.range 64).foldl
      (fun acc b => if 64 * w + b < n ∧ s.mem (64 * w + b) then acc + 2 ^ (63 - b) else acc) 0)).toInt

/-- `SETWORDSNEEDED(n)`. -/
def setwordsNeeded (n : Nat) : Nat := (n + 63) / 64

/-- A count as a C `int` holds it (modulo `2^32`, signed), which is what
`nv_write` receives for the `int` members of `statsblk`. -/
def asInt (v : Nat) : Int := (BitVec.ofNat 32 v).toInt

/-- A count as an `unsigned long` member of `statsblk` cast to `long`
(modulo `2^64`, signed). -/
def asLong (v : Nat) : Int := (BitVec.ofNat 64 v).toInt

/-- The final search state of HexGraphIso's dense search on `G`. -/
def finalState {n k : Nat} (G : Colored n k) : Nauty.Search n :=
  let (lab0, cellEnds) := Nauty.initialPartition G
  (Nauty.runState n (Nauty.rowsOf G) lab0 cellEnds).2

/-- What `dense_main` writes when nauty computes what HexGraphIso computes:
each generator HexGraphIso's search emits (`TraceRun.emitted`, tag 1), the canonical labelling (2), the orbits (3),
the canonical graph's setwords (4) and the statistics (5), the last of which,
`errstatus`, is 0. The statistics are written as the C types hold them
(`asInt`, `asLong`): nothing bounds the search's counters, and nauty never
reads them back to make a decision. -/
def expected {n k : Nat} (G : Colored n k) : List Int :=
  let r := Nauty.runColoredTraced G
  let m := setwordsNeeded n
  r.emitted.toList.flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) ++
  (2 :: r.result.canonlab.toList.map (fun (i : Nat) => (i : Int))) ++
  (3 :: (finalState G).orbits.toList.map (fun (i : Nat) => (i : Int))) ++
  (4 :: r.result.canong.toList.flatMap (rowWords m)) ++
  [5, asInt r.result.numorbits, asInt r.result.numgenerators, asLong r.result.numnodes,
    asLong r.result.numbadleaves, asInt r.result.maxlevel, asLong r.result.tctotal,
    asLong r.result.canupdates, 0]

end NautyVerified.Statement
