# K5: nontrivial cell tail (groups, placement, relink) and the `SegNCell` loop

## Status (interim, in progress)
Files (namespace `Track3.Refine.Nc`, Tier A), build in `~/track3-scratch/k5`:
- `NcSplitBase.lean` (builds): `RegK`, `Wrap`, value lemmas (`mash_bv`, `inc32`, `low4`, `addr_m4`, ...).
- `NcSplitPure.lean` (builds): `occ`, `ScanInv`, `PlaceInv` copied from `PureCellsCount` onto this model.
- `NcSplitScan.lean` (builds, no sorry): the group-scan blocks 387/393/404/414/421 (CPS).
Interface used: K4's `NcSegs.lean` (`SegNcHead`, `SegNcCount`, entry points `kNMash` 378 /
`kNGroups` 385). Target: K1's `SegNCell` (with `s'.numcells < 2 n`).
