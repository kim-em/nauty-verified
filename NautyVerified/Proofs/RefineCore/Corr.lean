import NautyVerified.Proofs.RefineCore.Model
import NautyVerified.Proofs.RefineCells.Corr
import NautyVerified.Proofs.RefineTrivial.Corr

/-!
# The model's state against HexGraphIso's refinement state

`Corr M s st`: the model state `s` (`RefineCore.St`) holds HexGraphIso's refinement state
`st` on `n` vertices with `M` words per set: `lab` and `ptn` below `n`, the active set, and
the scalars of the main loop.

`RunHex` is the pure fact a proof of `refine` takes about the model: on the inputs of
HexGraphIso's `refine` (the caller's facts of `Refine.refineSpec`), the model runs, returns
`refine`'s code, and leaves `refine`'s labelling, partition, active set and cell count.
`Proofs/RefineCore/HexList.lean` proves it (`run_refineCore`).
-/

namespace NautyVerified.RefineCore

open NautyVerified.Spec Hex.GraphIso.Nauty

/-- The model state `s` holds the refinement state `st`. -/
structure Corr {n : Nat} (M : Nat) (s : St) (st : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < n, s.ptn i = (st.ptn[i]! : Int)
  active : SetRep s.active M st.active
  numcells : s.numcells = st.numcells
  hint : s.hint = st.hint
  maxpos : s.maxpos = st.maxpos
  longcode : s.longcode = st.longcode

/-- The model's final contents hold `refine`'s labelling, partition, active set and cell
count. -/
structure Out {n : Nat} (M : Nat) (s : St) (st : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < n, s.ptn i = (st.ptn[i]! : Int)
  active : SetRep s.active M st.active
  numcells : s.numcells = st.numcells

/-- On the entry contents of `refine` (a labelling and a partition of size `n` with its last
position closed at `level`, `ptn` and `level` within `int`, at most `n` cells, the graph's
rows), the model runs, returns `refine`'s code (`cleanup` of the final `MASH`), and leaves
`refine`'s labelling, partition, active set and cell count. The other entry contents
(`count`, `workset`, `bucket`, `workperm`, `posp`) are arbitrary. -/
def RunHex : Prop :=
  ∀ {n : Nat} {ctx : Ctx n} {level : Nat} {lab ptn : Array Nat} {active : VSet n}
    {numcells : Nat} {P : Par} {s : St},
    P.n = n → P.level = (level : Int) → level < 2 ^ 31 → 64 * P.m < 2 ^ 31 → 0 < n →
    n < 2 ^ 30 →
    (∀ v < n, SetRep (fun k => P.g (v * P.m + k)) P.m ctx.g[v]!) →
    NautyVerified.Proofs.Refine.GSymm ctx →
    StOk n level { lab, ptn, active, numcells, hint := 0, maxpos := 0, longcode := numcells } →
    (∀ i < n, ptn[i]! < 2 ^ 31) → numcells ≤ n →
    (∀ i < n, s.lab i = (lab[i]! : Int)) → (∀ i < n, s.ptn i = (ptn[i]! : Int)) →
    SetRep s.active P.m active → s.numcells = numcells →
    ∃ s', run P s = some ((((refine ctx level lab ptn active numcells).longcode : Nat) : Int), s') ∧
      Out P.m s' (refine ctx level lab ptn active numcells)

end NautyVerified.RefineCore
