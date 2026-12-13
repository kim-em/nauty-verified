# K2: SegTriv (region T, the trivial pass) — DONE

`Track3.Refine.seg_triv : SegTriv` is proved, exactly as stated in `Segs.lean`. That is K1's current
statement, which has the extra hypothesis `s'.numcells < 2 * P.n`. It holds for any layout
(`[WellFormedLayout t3Prog]`). There is no sorry or native_decide, and no new axioms:
`#print axioms Track3.Refine.seg_triv` gives `[propext, Classical.choice, Quot.sound]`.
Everything builds in `~/track3-scratch/k2` (`lake build Track4.Fn.T3Refine.TrivCell`). Each file
takes 2-10 s; the eight files take about 42 s together.

## Files (P/Track4/Fn/T3Refine/, namespace Track3.Refine, Tier A, about 1800 lines)
Import chain: TrivDefs <- TrivPart <- {TrivScan, TrivInv}; TrivDefs <- {TrivSplit, TrivLink};
{TrivPart, TrivSplit, TrivLink, TrivInv} <- TrivGlue; everything <- TrivCell.
The lead should import `Track4.Fn.T3Refine.TrivCell`; it is the only file the composition needs.

- `TrivDefs.lean`:
  - `tvRow P v` (= `P.g + ofNat (8*(M*v))`, gptr).
  - `TvB t P v s fr d` (At, Loc, MapT, `rdi = tvRow P v`) and `TvC` (= `TvB` plus r8 cell1,
    r9 cell2, r10 `ofInt next`), with `.congr` and `TvB.mem`.
  - Value lemmas `tv_*`: sx, shr-6, `bit`, the graph address, `movl` values, `incl`, MASH
    (`tv_mash_bv`), the `A_ACT` address.
- `TrivPart.lean`: `.Lt_part`.
  - `tp_load` (141: cmp/jg, the `lab[c1]` load, its word and bit, the shift-by-cl split),
    `tp_test` (149: test/jz, `++c1`), `tp_swap` (153: the swap, `--c2`).
  - `TvLabOk`.
  - `t_part`: the loop by induction on `split`'s fuel, exiting at 159 with `split`'s result,
    `c1 = c2 + 1`, the bounds and `TvLabOk`.
- `TrivScan.lean`:
  - `tc_head` (119: `cell1 >= n` goes to kMain 64) and `tc_load` (122: `next`, `cell2 = cell1`).
  - `ts_step` and `t_scan` (124: the `cellEnd` loop by induction on its fuel).
  - `ts_scanned` (129: singleton unlink `count[prev] = next` unless `cell1 = 0`, back to 119; or
    to 141 with c1/c2 set).
- `TrivSplit.lean`:
  - `tvBumpS`; `tq_cond` (159: prev = cell1, the two tests to 216 / 165).
  - `tq_bump` (165: ptn store, MASH, `incl *numcells`).
  - `tq_act1/2/3` (173/188/200: `&active[x>>6]` and `bit x`); `tq_test` (180: ISELEMENT(active,
    cell1)); `tq_size` (182: `c2-cell1 >= cell2-c1`).
- `TrivLink.lean`:
  - `tvAddS`; `tq_or1` (195: ADDELEMENT cell1, hint) and `tq_or2` (208: ADDELEMENT c1, hint).
  - `tq_link` (212) and `tq_next` (216: back to 119).
- `TrivInv.lean` (pure):
  - `TvInv P s` (lab range, ptn I32, ptnLast, numcells >= 0, Scr).
  - `tv_trivSplit_nc`, `tv_trivSplit_nc_pos`, `tv_trivCells_nc` (`*numcells` only grows along
    `trivCells`).
- `TrivGlue.lean`:
  - `tvLinkS`; `t_add_c1` (200 to 119) and `t_add_cell1` (188 to 119).
  - `tinv_lab`, `tinv_link`.
  - `t_splitcell`: one nonsingleton cell, 141 to 119, against `split` plus `trivSplit`, all
    branches.
- `TrivCell.lean`:
  - `tt_setup` (114: gptr, prev = cell1 = 0) and `TvPost`.
  - `t_cells`: the `.Lt_cell` loop by induction on `trivCells`'s fuel, from `TvInv`,
    `prev < n` and `cell1 < 2^31`.
  - `seg_triv`.

## Notes
- Every `none` of the model (`split` fuel, `next <= cell1`, `trivCells` fuel) is ruled out by
  the hypothesis `trivCells ... = some s'`. Nothing is assumed beyond SegTriv's hypotheses.
  Glob gives lab, ptn32, ptnLast and nc.1; Scr gives count I32 and lc.
- 32-bit `incl` overflow: `numcells + 1 <= (trivSplit ..).1.numcells <= s'.numcells < 2n`, from
  `tv_trivCells_nc` and K1's new hypothesis `s'.numcells < 2 * P.n`.
- `SegTCell` (K1's suggested head statement) is NOT proved. As stated it lacks a bound on
  `cell1`: `cmpq %rbp, %r8` is a signed compare, so it is wrong for `cell1 >= 2^63`. `t_cells`
  is the proved head lemma; it has `cell1 < 2^31` and `TvInv` instead of `HInv`. Nothing in the
  composition uses `SegTCell`.
- Pitfalls found:
  1. Inside `sym`, `Nat.cast` turns into `NatCast.natCast`, which `omega` does not see. Derive
     every arithmetic fact before `sym`, in implication form if it depends on a branch.
  2. A `have` stating an equation between kstep-produced BitVec terms (e.g. the signExtend of a
     loaded int) makes a later `kstep` time out at the declaration (whnf). Prove such a fact at
     its use site instead.
  3. A jump target that is a label directive (e.g. 200) must be the target index of the next
     lemma (`tA 200`, not `tA 201`). Otherwise unification unfolds `addrOf` and hits the
     maximum recursion depth.
  4. A multi-line `{ s with a := .., \n b := .. }` inside a binder fails to parse. Use a helper
     `def` instead.
