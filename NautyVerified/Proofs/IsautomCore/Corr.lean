import NautyVerified.Proofs.IsautomCore.Model
import NautyVerified.Spec.Setwords
import HexGraphIso.Nauty.Search.Refine

/-!
# The model's inputs against HexGraphIso's `isautom`

`RunHex` is the pure fact the C caller (`isautom`, the wrapper, called through the dispatch
vector with `digraph = FALSE`) takes about the model: on the inputs the caller knows (a graph
whose rows are the `ctx.g` rows, `perm` of vertices below `n`, `digraph = 0`), the model runs
and returns `1` or `0` as HexGraphIso's `isautom ctx perm`.
`Proofs/IsautomCore/Hex.lean` proves it (`run_isautom`).
-/

namespace NautyVerified.IsautomCore

open NautyVerified.Spec Hex.GraphIso.Nauty

/-- The model inputs `P` hold the graph `ctx` and `perm` on `n` vertices, undirected. -/
structure Inputs {n : Nat} (ctx : Ctx n) (perm : Array Nat) (P : Par) : Prop where
  n_eq : P.n = n
  digraph_eq : P.digraph = 0
  n_pos : 0 < n
  n_le : n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  rows : ∀ v < n, SetRep (row P v) P.m ctx.g[v]!
  permEq : ∀ i < n, P.perm i = (perm[i]! : Int)
  perm_lt : ∀ i < n, perm[i]! < n

/-- On such inputs the model runs and returns HexGraphIso's `isautom`. -/
def RunHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {perm : Array Nat} {P : Par},
    Inputs ctx perm P → run P = some (if isautom ctx perm then 1 else 0)

end NautyVerified.IsautomCore
