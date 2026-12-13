# K3: SegNtW (kNt 219 -> kNCell 300)

## STATUS: `seg_ntW : SegNtW` PROVED (statement exactly as in `Segs.lean`, unchanged)
Build: `~/track3-scratch/k3`, `lake build Track4.Fn.T3Refine.NtW` (all four files ~20 s cold).
No sorry, no native_decide. `#print axioms Track3.Refine.seg_ntW`:
`[propext, Classical.choice, Quot.sound]`.
Uses from `Glob` only `Glob.lab`; from `Scr` only `Scr.lc`; from `Fx` only `nlt nM Mlt`
(so robust to K1's Glob change of 2026-12-13).

Files (namespace `Track3.Refine`, Tier A: import chain Segs -> NtWBase -> NtWLoop -> NtWEnd -> NtW):
- `NtWBase.lean`: `NtWI` (At + Loc + MapT + rdx = split1, rsi = split2, rdi = workset), `NtWI.congr`,
  `ntw_clear` (index 222, induction on k: model `wsClear`).
- `NtWLoop.lean`: `ntw_add_or` (239, `orq` RMW), `ntw_add_step` (230 -> 239, shift-by-cl
  branches all closed by `ntw_add_or`), `ntw_add_exit`, `ntw_add` (230 -> 242, induction:
  `wsFill`), `ntw_wlo` (244 -> 249, `wsLo`, needs nonzero word j0 with j <= j0 < M; fuel-0
  case refuted by omega), `ntw_wn` (251 -> 256, `wsHi`, j0 < j <= M; keeps r8).
- `NtWEnd.lean`: `NtWB` (At + Loc + r12 + r14), `NtWB.congr`, `nw_mode_congr`, `nw_mash_val`,
  `ntw_mash` (256 -> 267: wn, v1, v2, MASH stored in S_LC), `ntw_go` (297 -> 300), `ntw_window`
  (289), `ntw_pair_c` (285), `ntw_pair_b` (278), `ntw_pair` (270), `ntw_mode` (267 -> 300).
- `NtW.lean`: pure facts `nw_bit_ne`, `nw_or_ne`, `nw_addElt_self/_ne`, `nw_wsFill_ne`,
  `nw_ntWs_ne` (word of lab[split1] nonzero in `ntWs`), `nw_wsLo_le`, `nw_wsHi_gt`; glue
  `ntw_start` (219), `ntw_cleared` (228), `ntw_added` (242), `ntw_wlo_done` (249), `nw_at`;
  `seg_ntW`.

## Pitfalls (new)
- `ModeRegs.congr` already exists in K4's `NcCountLib.lean`: mine is `nw_mode_congr` (clash
  would only show when everything is imported together).
- Passing explicit model states matters: `ntw_add ... _` unified the state with `s` from
  `hg.lab`'s type; give `{ s with ws := ... }` explicitly and `change` the NtWI hypothesis to
  `{ s with ws := ntWs P s split1 split2 }` after the fill loop.
- `omega` cannot see through `{ s with .. }.lab i`: prove bounds on `s.lab i` first, pass them.
- `-8(%rdi,%r9,8)`: `BitVec.ofInt 64 (-8 : Int64).toInt`; rewrite with `decide` to `-8#64`, then
  BitVec algebra (omega/toNat route hit kernel deep recursion).
- shift by `%cl` with symbolic count: name the count (`rename_i cnt`, prove `cnt = c % 64`),
  `by_cases c % 64 = 0`, else `simp [.., hlt]`, `intro`, `split`, `all_goals (try intro _; refine
  next_lemma ...)` — each leaf is the same continuation lemma (rax = `bit c` by `rfl` lemma).

## SegSplit2 / SegNDone
- SegNDone: K1's (`Finish.lean`, `seg_nDone`); not touched.
- SegSplit2: K1-state.md did not list it as done when K3 started, so K3 proved it too:
  `NtWSplit2.lean`, `ntw_seg_split2 : SegSplit2` (Sp2I invariant; `sp2_and` 98, `sp2_not` 97,
  `sp2_pick` 89, `sp2_scan` 100 = `cellEnd` by induction, `sp2_done` 105). Axioms: propext,
  Classical.choice, Quot.sound. K1's `Split2.lean` (`seg_split2`) appeared meanwhile:
  `NtWSplit2.lean` is a DUPLICATE — lead: keep one, drop the other (no name clashes either way;
  NtWSplit2 imports NtW for `nw_at`, `nw_r9`, `nw_bit_eq`, `nw_mash_val`).

## Final
Done; K3 stopped. Not touched: Segs/State/StateLib (no statement changes needed).
