import NautyVerified.Proofs.Sparse.BestcellSgCore.Model
import HexGraphIso.Nauty.Sparse.Target

/-!
# The model's inputs against HexGraphIso's `Sparse.bestcell`

`RunHex` is the pure fact the C caller (`bestcell_sg`, under `targetcell_sg`) takes about
the model: on the inputs `Sparse.Bestcell.Pre` describes (a sparse graph `G` whose `v`,
`d`, `e` arrays are the model's, `lab` a permutation of `0 .. n-1`, `ptn` of size `n` whose
last cell is closed at `level`), the model runs from any contents of `w1 .. w4` and returns
HexGraphIso's `Sparse.bestcell (ofGraph G) lab ptn level`.
`Proofs/Sparse/BestcellSgCore/Hex.lean` proves it (`run_bestcell`).

`e` may be longer than the graph's neighbour array (`elen_ge`): the caller passes `nde`, or
`1` with `nv_bcsg_e0` when the graph has no edges.
-/

namespace NautyVerified.Sparse.BestcellSgCore

open Hex.GraphIso.Nauty.Sparse (Graph)

/-- The model inputs `P` hold the graph `G`, `lab` and `ptn` on `n` vertices at `level`. -/
structure Inputs {n : Nat} (G : Hex.SparseGraph n) (lab ptn : Array Nat) (level : Nat) (P : Par) :
    Prop where
  n_eq : P.n = n
  level_eq : P.level = (level : Int)
  n_pos : 0 < n
  n_lt : n < 2 ^ 31
  vEq : ∀ k < n, P.v k = (Graph.ofGraph G).offsets[k]!
  dEq : ∀ k < n, P.d k = ((Graph.ofGraph G).degree k : Int)
  elen_ge : G.neighbors.size ≤ P.elen
  eEq : ∀ j < G.neighbors.size, P.e j = ((Graph.ofGraph G).neighbor j : Int)
  labEq : ∀ i < n, P.lab i = (lab[i]! : Int)
  lab_lt : ∀ i < n, lab[i]! < n
  lab_onto : ∀ p < n, ∃ j < n, lab[j]! = p
  ptn_size : ptn.size = n
  ptnEq : ∀ i < n, P.ptn i = (ptn[i]! : Int)
  last : ptn[n - 1]! ≤ level

/-- On such inputs the model runs, from any contents of the arrays it writes, and returns
HexGraphIso's `Sparse.bestcell`. -/
def RunHex : Prop :=
  ∀ {n : Nat} {G : Hex.SparseGraph n} {lab ptn : Array Nat} {level : Nat} {P : Par} (s : St),
    Inputs G lab ptn level P →
    ∃ s', run P s =
      some (((Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level : Nat) : Int), s')

end NautyVerified.Sparse.BestcellSgCore
