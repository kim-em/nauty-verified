# P2: pure layer of `t3_refine` — DONE

`Track3.Refine.run_refine` is proved **exactly as published in P1-model.md** (no change to
`Model.lean` or the statement; the only textual difference is that the one-line
`open NautyVerified.Spec (SetRep) Hex.GraphIso.Nauty (VSet RefineSt Ctx)` is split into two `open`
lines, which Lean requires). No sorry, no native_decide, no new axioms:
`#print axioms Track3.Refine.run_refine` = [propext, Classical.choice, Quot.sound]
(also for `inv_init`, `inv_step`, `inv_glob`). Built in `~/track3-scratch/p1lean`
(`lake build Track4.Fn.T3Refine.PureInv`, which includes PureMain).

## Files (all new, `P/Track4/Fn/T3Refine/`), import chain in this order
| file | namespace | content |
|---|---|---|
| PureNtA.lean | `Track3.Refine.Pure` | `prj` (St without ws), `ntCell_cell`: `ntCell` = track 2's `Cells.cell` on every field (bucket too when the cell splits; ours zeroes/fills exactly track 2's window), `members_rest` (closed form of the member loop) |
| PureNtB.lean | `.Pure` | `R` (= track 2 `Corr` on `prj s`), `nt_list_sim` (track 2's `list_sim` for `ntCells`, incl. the no-op tail relink of an unsplit cell, `relink_unsplit`) |
| PureNtPass.lean | `.Pure` | workset (`wsClear`/`wsFill` SetRep, `wsLo`/`wsHi` window), `pass_nt`: `pass` with split1 < split2 = `refineNontrivial`, pair mode by `vcount_pair`+`worksetOf_pair`, window mode by `vcount_window` |
| PureTrivA.lean | `.Pure` | `split_sim` (= `splitCellLoop`), `trivSplit_yes/no` (= `trivialSplit` + list update) |
| PureTrivB.lean | `.Pure` | `Bnd` (StOk, ptn < 2^31, hint < n, maxpos < n), `tr_list_sim` (PassL.prune/keep/split) |
| PurePick.lean | `.Pure` | `nextFrom_eq` (= `VSet.nextElem`), `pick_eq` (= `pickSplit`, needs hint < n) |
| PureLoop.lean | `.Pure` | `pass_triv`, `loop_sim` (fuel above `refineFuel`) |
| PureMain.lean | `Track3.Refine` | `Holds`, **`run_refine`** |
| PureInv.lean | `Track3.Refine` | main-loop invariant for the Kraken composer (below) |

Helpers are in the sub-namespace `Track3.Refine.Pure` to avoid clashes with the Kraken agents'
names in `Track3.Refine`; only `Holds`, `run_refine`, `Inv`, `inv_*`, `*_nc` are in `Track3.Refine`.

## Extra: loop-head invariant (PureInv.lean), for State.lean's `Glob`
- `Inv n P level k s` (`∃ st`, R, valid list, Bnd, `st.numcells < 2n`, `refineFuel st < k`).
- `inv_init`: holds for `run`'s state after `build` (fuel `4n+8`), under the run_refine hyps.
- `inv_step`: `Inv (k+1) s`, `s.numcells < n`, `pick … = some split1` ⇒ the loop body's `pass`
  returns `some s1` with `Inv k s1` (exactly `loop`'s `split2`/`delElt`/`mash`).
- `inv_glob`: `Inv` ⇒ lab ∈ [0,n), ptn ∈ [0,2^31), ptn(n-1) ≤ level, numcells ∈ [0,2n),
  hint, maxpos ∈ [0,n).
- NOTE: State.lean's `Glob.nc : s.numcells ≤ P.n` does NOT follow from `RefinePre` (its
  `numcells ≤ n` need not be the true cell count, e.g. numcells = n-1 with the unit partition
  splits to ~2n-2). Provable: `< 2n` (track 4's `StI.nc` uses the same). Glob.nc should be
  weakened to `s.numcells < 2 * P.n` (still I32 since n < 2^30).

## Notes for the lead
- `PureCellsCount.lean` and `PureCellsHex.lean` (P1's copies of track 2) both define
  `Track3.Refine.Cells.fill_eq`, `zero_eq`, `copy_eq`, `mash_lt`: they cannot be imported
  together (final import-everything would fail if anything imports PureCellsCount). My files
  use only the PureCellsHex side. Fix: rename/namespace the PureCellsCount ones, or drop it.
- Nothing new under `NautyVerified/`; P/lakefile.toml needs no glob change (the Pure*.lean are
  under `Track4`).
