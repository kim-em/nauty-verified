import NautyVerified.Proofs.Sparse.RefineSg.Model
import NautyVerified.Proofs.Sparse.Refine.Model
import NautyVerified.Spec.Setwords

/-!
# The model of `refine_sg_pure` against HexGraphIso's refinement state

The pure contract `refine_sg`'s proof (with `refine_sg_pure` an external call) takes
about the model `RefineSg.run`, as `RefineCells.RunHex` is for dense `refine`.

* `GraphRep P G`: the model's read-only inputs hold the graph `G` (`v`, `d`, `e` as
  `SparseGraphAt` describes them, `e` with at least `G.neighbors.size` entries).
* `Corr P s t`: the model state `s` holds the fields of HexGraphIso's `RefineSt` `t`
  that `refine_sg` keeps (`Refine.Same`'s: `lab`, `ptn`, `active`, the queue as
  `act[0..nactive-1]`, `numcells`, `longcode`).
* `ScrOk P s`: the scratch facts `refine_sg` keeps between calls: the marks' values in
  `[1, 32000]` with every mark in `[0, value]` (`MarksAt`), `HITS` naturals below `2^31`
  on `[0, n)` (`HitsOk`).
* `CstRep s t`: `CELLSTART` holds `t`'s cell starts at every vertex (needed when `init`
  is not set, i.e. after the distance split).

`RunHex`: for `n > 0` (`run`'s `Dom` needs it), from the state `refine_sg`'s main loop
starts in (`t`, valid, within the cell budget, its loop known to stop by its own test
within `n` splitters, as `Refine.entry_saturated` gives), `run` succeeds and leaves `Corr` of HexGraphIso's loop
result with the final `MASH(longcode, numcells)`, `ScrOk` again, and the result's
validity and cell bound.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open Hex.GraphIso.Nauty (bcount)
open NautyVerified.Spec (SetRep)
open NautyVerified.Spec.SortC (iterF)
open NautyVerified.Proofs.Sparse.Refine (loopStep)

/-- The model's read-only inputs hold `G`. -/
structure GraphRep {n : Nat} (P : Par) (G : Hex.SparseGraph n) : Prop where
  size : P.n = n
  v : ∀ x < n, P.v x = (Graph.ofGraph G).offsets[x]!
  d : ∀ x < n, P.d x = ((Graph.ofGraph G).degree x : Int)
  e : ∀ p < G.neighbors.size, P.e p = ((Graph.ofGraph G).neighbor p : Int)
  elen : G.neighbors.size ≤ P.elen

/-- The model state `s` holds the fields of `t` that `refine_sg` keeps. -/
structure Corr {n : Nat} (P : Par) (s : St) (t : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = (t.lab[i]! : Int)
  ptn : ∀ i < n, s.ptn i = (t.ptn[i]! : Int)
  active : SetRep s.active P.m t.active
  nactive : s.nactive = t.queue.size
  queue : ∀ i < t.queue.size, s.act i = (t.queue[i]! : Int)
  numcells : s.numcells = (t.numcells : Int)
  longcode : s.longcode = t.longcode

/-- The scratch facts `refine_sg` keeps between calls. -/
structure ScrOk (P : Par) (s : St) : Prop where
  mv1 : 1 ≤ s.mv1 ∧ s.mv1 ≤ 32000
  mv2 : 1 ≤ s.mv2 ∧ s.mv2 ≤ 32000
  vm1 : ∀ i < P.vm1sz, 0 ≤ s.vm1 i ∧ s.vm1 i ≤ s.mv1
  vm2 : ∀ i < P.vm2sz, 0 ≤ s.vm2 i ∧ s.vm2 i ≤ s.mv2
  hits : ∀ i < P.n, 0 ≤ s.hits i ∧ s.hits i < 2 ^ 31

/-- `CELLSTART` holds `t`'s cell starts. -/
def CstRep {n : Nat} (s : St) (t : RefineSt n) : Prop :=
  ∀ v < n, s.cst v = (t.cellstart[v]! : Int)

/-- `refine_sg_pure` on the main loop's entry state computes HexGraphIso's main loop
and the final `MASH`. -/
def RunHex : Prop :=
  ∀ {n : Nat} {G : Hex.SparseGraph n} {level : Nat} {t : RefineSt n} {P : Par} {s : St}, 0 < n →
    GraphRep P G → P.level = (level : Int) → level < 2 ^ 31 → n < 2 ^ 30 →
    n ≤ 64 * P.m → 64 * P.m < 2 ^ 31 → n ≤ P.vm1sz → n ≤ P.vm2sz →
    t.Valid level → t.numcells + n ≤ 2 * n + bcount t.ptn level n → t.longcode < 2 ^ 31 →
    (let fin := iterF (loopStep (.ofGraph G) level) n t
     fin.queue.isEmpty = true ∨ n ≤ fin.numcells) →
    Corr P s t → ScrOk P s → (P.init = false → CstRep s t) →
    let fin := iterF (loopStep (.ofGraph G) level) n t
    ∃ s', run P s = some s' ∧
      Corr P s' { fin with longcode := Hex.GraphIso.Nauty.mash fin.longcode fin.numcells } ∧
      ScrOk P s' ∧ fin.Valid level ∧ fin.numcells + n ≤ 2 * n + bcount fin.ptn level n

end NautyVerified.Sparse.RefineSg
