# K2: SegTriv (region T, the trivial pass) — interim

Files (P/Track4/Fn/T3Refine/, namespace Track3.Refine): TrivDefs.lean (TB/TC invariants, value
lemmas), TrivPart.lean (`.Lt_part` loop: tp_load, tp_test, tp_swap, t_part).
- 2026-12-13: TrivDefs, TrivPart build, no sorry.
- TrivScan (tc_head, tc_load, ts_step, t_scan, ts_scanned), TrivSplit (tq_cond, tq_bump,
  tq_act1/2/3, tq_test, tq_size), TrivLink (tq_or1, tq_or2, tq_link, tq_next), TrivCell
  (tt_setup) build, no sorry. Remaining: the glue (trivSplit path, trivCells induction, SegTriv).
- TrivInv, TrivGlue (t_add_c1, t_add_cell1, t_splitcell: one nonsingleton cell, all branches) build, no sorry.
