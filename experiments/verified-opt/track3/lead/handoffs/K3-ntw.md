# K3: SegNtW (kNt 219 -> kNCell 300) — interim

Status (in progress): files `P/Track4/Fn/T3Refine/NtW*.lean`, namespace `Track3.Refine`.
- `NtWBase.lean`: `NW` (At + Loc + MapT + rdx/rsi/rdi), `NW.congr`, `ntw_clear` (.Lnt_clear,
  induction on `k`, model `wsClear`). PROVED.
- add loop (`ntw_add_or`, `ntw_add_step`, `ntw_add_exit`, `ntw_add` = `wsFill`), `ntw_wlo`
  (`wsLo`, needs a nonzero word `j0 < M`, `j ≤ j0`), `ntw_wn` (`wsHi`, `j0 < j ≤ M`): proved in
  scratch, being moved to `NtWLoop.lean`.
- Remaining: straight-line 256..300 (MASH, mode setup), pure facts (workset word of lab[split1]
  nonzero), the composed `seg_ntW : SegNtW`.
SegNDone: already proved by K1 (`Finish.lean`, `seg_nDone`) — not touched.
