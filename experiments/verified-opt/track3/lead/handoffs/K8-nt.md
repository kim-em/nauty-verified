# K8: nontrivial pass (`seg_nt`), continuing K5 -- DONE

## SEG_NT PROVED
`Track3.Refine.seg_nt : SegNt`, exactly the statement in `Segs.lean`, for any layout
(`[WellFormedLayout t3Prog]`). File `NtPass.lean`; the lead imports `Track4.Fn.T3Refine.NtPass`.
`#print axioms Track3.Refine.seg_nt`: `[propext, Classical.choice, Quot.sound]` (also checked for
`Nc.seg_nCellK`, `Nc.nc_tail_all`, `Nc.nc_copied`). There is no sorry and no native_decide.
Everything builds in `~/track3-scratch/k5` (`lake build Track4.Fn.T3Refine.NtPass`). Each new file
takes 2-5 s. K5's files are unchanged.

## Files (all new, in `P/Track4/Fn/T3Refine/`, namespace `Track3.Refine.Nc` except `NtPass`)
Import chain: NcRelinkAct <- NcRelink <- NcLoopPure <- NcLoopCell <- NcLoopSplitPure <- NcLoopSplit <- NcLoop <- NtPass.
- `NcRelinkAct.lean`:
  - `actFix a cell1 mp` (= ntCell's `if isElt .. then .. else delElt (addElt ..) mp`).
  - Blocks `nc_cp_and` (474), `nc_cp_or` (467) and `nc_cp_test` (465).
  - **`nc_copied`** (456 -> 476).
- `NcRelink.lean`:
  - `nc_sub_step`/`nc_sub_scan` (487, = `cellEnd`), `nc_subnext` (500), `nc_link2` (497), `nc_subcell` (492), `nc_sub_head` (483), `nc_subdone` (503), `nc_tail` (476).
  - **`nc_relink`** (483 -> 503: P1's `relink`, by induction on the fuel; fuel 0 is refuted by `cell2 + 1 - c1 <= k`).
  - `rlR`, and **`nc_tail_all`** (476 -> 300: `r8 = ofInt next`, `r11 = (rlR ..).2`).
- `NcLoopPure.lean` (pure):
  - `NcInv` (lab range, ptn I32, ptnLast, numcells >= 0, `Scr`, `longcode < 2^15`).
  - `scan_inv` (ScanInv up to `bmax+1`), `scan_bnd` (bucket/ptn I32 through the scan).
  - `place_ok` (PlaceInv at `cell2+1` plus the bucket/workperm I32), `relink_bnd` (count I32, `prev < n`).
  - `ntCell_nc`, and `ntCells_nc` (`*numcells` only grows along `ntCells`).
- `NcLoopCell.lean`:
  - `cellS`, `mS`, `CellPost` (the post of one nonsingleton cell, including `NcInv` of the new state and `prev < n`).
  - `RegK.mapN`, `FrFix.ofK`.
  - **`nc_cell_mash`** (378 -> 300).
- `NcLoopSplitPure.lean`:
  - `sc0`/`scR`/`plR`/`sS` (ntCell's split branch).
  - `split_pure` (every pure fact of the split branch, including `NcInv` of the result).
- `NcLoopSplit.lean`: **`nc_cell_split`** (385 -> 300: groups, scan loop, grouped, place loop, placed, copy loop, copied, tail and relink).
- `NcLoop.lean`:
  - **`nc_cell`** (321 -> 300: `seg_ncCount`, then mash or split, matched against `ntCell`).
  - `SegNCellK` and **`seg_nCellK`** (induction on `ntCells`'s fuel, with `seg_ncHead` at the head).
- `NtPass.lean`: **`seg_nt`** = `seg_ntW` + `seg_nCellK` + `seg_nDone`.

## Statement change: `SegNCell` is unprovable as published
`SegNCell` (Segs.lean, a suggestion that nothing else uses) has two problems:
1. It has no bound on `cell1`, and `r8 = BitVec.ofNat 64 cell1` wraps. For `cell1 = 2^64` the model
   stops (`ntCells _ (2^64) _ s = some s`), but the code runs the pass from cell 0. So it is false.
2. `HInv` gives only `longcode < 2^31`, while K5's `ScanInv.init` needs `longcode < 2^15`.

I proved the corrected `SegNCellK` instead. It has `cell1 < 2147483648`, and it uses `NcInv` (which has
`longcode < 32768`) in place of `HInv`. Its post is the same as `SegNCell`'s. `seg_nt` establishes
`NcInv` from `Glob`, `Scr` and `ntS`'s `mash`. Every `none` of the model (members > n+1, `next <= cell1`,
the fuel) is excluded by the `= some` hypothesis.

## Pitfalls (new)
- In `nc_subcell`, a local `have skip : ∀ q, ... → Eventually ...` placed before `kstep`s made every
  following `sym` block hit the heartbeat limit (whnf). Wrapping it with `Wrap` did not help.
  Calling the next block's lemma directly in each branch fixed it. So define such continuations
  only after the last `kstep`, as K5 does with `key`.
- `rw [if_pos h] at h'` failed on `ntCells`'s unfolded `ite`. `simp only [eq_true h, ↓reduceIte] at h'` works.
- Do not use the name `next` for a theorem variable (K4's pitfall): I use `nx`.

## Open items
- None for `SegNt`. The lead can now discharge `hNt` in `ContractLoop`/`Fast` with `seg_nt`.
