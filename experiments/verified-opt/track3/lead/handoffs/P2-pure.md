# P2: pure layer of `t3_refine` (`run_refine`) — progress log

Started from P1-model.md. Plan: P1's 5 steps. Files (all new, `P/Track4/Fn/T3Refine/`):
- `PureNt.lean`: `ntCell` vs track 2's `Cells.cell` (bucket equal globally when the cell splits),
  `ntCells` vs Hex `refineNontrivial` (adapted copy of track 2's `list_sim`).
- `PureWs.lean`: workset build, window bounds.
- `PureTriv.lean`: trivial pass.
- `PureMain.lean`: pick, loop, `run_refine`.

## Status
(in progress) Proved, no sorry (build in ~/track3-scratch/p1lean): PureNtA (`ntCell_cell`: ntCell =
track 2's `Cells.cell` but bucket), PureNtB (`nt_list_sim`), PureNtPass (`pass_nt`: pass with
split1 < split2 = `refineNontrivial`, both count modes), PureTrivA (`split_sim`, `trivSplit_yes/no`),
PureTrivB (`tr_list_sim`), PurePick (`pick_eq`). Next: PureMain (loop, run_refine).
Note for the lead: PureCellsCount.lean and PureCellsHex.lean both define `Cells.fill_eq`,
`Cells.zero_eq`, `Cells.copy_eq`, `Cells.mash_lt` -> they cannot be imported together (clash
at the final import-everything). My files import only the PureCellsHex side.
