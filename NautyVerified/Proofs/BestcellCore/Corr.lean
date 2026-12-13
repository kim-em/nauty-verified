import NautyVerified.Proofs.BestcellCore.Model
import NautyVerified.Spec.Setwords
import NautyVerified.Spec.Bestcell

/-!
# The model's inputs against HexGraphIso's `bestcell`

`RunHex` is the pure fact the C caller (`bestcell`, under `targetcell`) takes about the
model: on the inputs `Bestcell.Pre` describes (a graph whose rows are the `ctx.g` rows,
`lab` below `n`, `ptn` of size `n` whose last cell is closed at `level`), the model runs
from any contents of `workperm`, `workset` and `bucket`, and returns HexGraphIso's
`bestcell ctx lab ptn level`. `Proofs/BestcellCore/Hex.lean` proves it (`run_bestcell`).
-/

namespace NautyVerified.BestcellCore

open NautyVerified.Spec Hex.GraphIso.Nauty

/-- The model inputs `P` hold the graph `ctx`, `lab` and `ptn` on `n` vertices at `level`. -/
structure Inputs {n : Nat} (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (P : Par) : Prop where
  n_eq : P.n = n
  level_eq : P.level = (level : Int)
  n_pos : 0 < n
  n_le : n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  rows : ∀ v < n, SetRep (row P v) P.m ctx.g[v]!
  labEq : ∀ i < n, P.lab i = (lab[i]! : Int)
  lab_lt : ∀ i < n, lab[i]! < n
  ptn_size : ptn.size = n
  ptnEq : ∀ i < n, P.ptn i = (ptn[i]! : Int)
  last : ptn[n - 1]! ≤ level

/-- On such inputs the model runs, from any contents of the arrays it writes, and returns
HexGraphIso's `bestcell`. -/
def RunHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {lab ptn : Array Nat} {level : Nat} {P : Par} (s : St),
    Inputs ctx lab ptn level P →
    ∃ s', run P s = some (((bestcell ctx lab ptn level : Nat) : Int), s')

end NautyVerified.BestcellCore
