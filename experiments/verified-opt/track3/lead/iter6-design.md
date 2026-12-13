# Iteration 6 (CT3): cellend kept in count[c+1]

Branch `t3/c3` (worktree `~/track3-scratch/wt-c3`), asm commit `33294b63` on top of iteration 5
(T1, ELF 8f340347). RP's snapshot `0b4a9c2b` (on `t3/rp`) applied to T1's `t3.s` with no conflict.

## Asm (frozen)

ELF `~/track3-scratch/c3/build-1/dense`, sha256
`3867c9a3fccfaf7b6cbd8ecc7b895bd3b80e49c98b19178d301ed5f5597b1a33`.
- t3_refine 0x4098c0..0x40a02d (1901 bytes; T1 was 1875). Every later routine stays where it is in
  iteration 5 (t3_targetcell 0x40a040, t3_isautom 0x40a340, t3_refa 0x40a400, t3_free 0x40a545),
  so only chunk054 (t3_refine) and t3_pad0 change.
- outcheck 149/149; decoder 0 disagreements (10473 instructions, whole and 62 regions);
  randtest seeds 1, 2, 3 x 120 vs 8f340347: all identical.
- Counts vs 8f340347 (`~/track3-scratch/c3/counts-2.json`): instructions 1.129 / 1.123, cycles
  1.129 / 1.122 (total / paired geomean).

## What changes (C of the asm)

Invariant (EndInv): for every cell start `c` (c = 0 or ptn[c-1] <= level) with ptn[c] > level,
`count[c+1] = cellEnd(c)`. Slot c+1 lies inside the cell, so it is never a list slot.

1. Init (`.Linit_cell`): if `cell1 != cell2`: `count[cell1+1] = cell2` (before the `cell1 != 0`
   test, so cell 0 too). The scan stays.
2. Main loop (`.Lmain` .. `.Lsplit2_done`): `split2 = ptn[split1] > level ? count[split1+1] : split1`
   (`movslq`, sign-extended). The scan loop `.Lsplit2` is gone.
3. Trivial walk head (`.Lt_cell`): `next = count[cell1]`; if `ptn[cell1] <= level` singleton as
   before; else `cell2 = count[cell1+1]` and go to `.Lt_split`. The scan `.Lt_scan` is gone.
4. Trivial split link (`.Lt_link`, split case only, before the old two writes):
   `if (c2 != cell1) count[cell1+1] = c2; if (c1 != cell2) count[c1+1] = cell2;`
   then as before `count[c1] = next; count[cell1] = c1; prev = c1`.
5. Nontrivial walk head (`.Ln_cell`): as 3 (`.Ln_scan` gone).
6. Nontrivial, `bmin == bmax` (cell not split): after the MASH,
   `count[cell1] = next; count[cell1+1] = cell2; prev = cell1;` and the relink is skipped
   (jump to `.Ln_subdone`).
7. Relink (`.Ln_sub`, split case): per sub-cell `[c1, c2]` with `c1 != c2`:
   `count[c1+1] = c2` first, then as before `if (c1 != cell1) { count[c1] = next;
   count[prev] = c1; prev = c1; }`. The ptn sub-cell scan `.Ln_subscan` stays.

Frame (136) and stack (192) unchanged; t3_refa unchanged.

## Model plan

The old model (`Fn/T3Refine/Model.lean`) and its pure layer (`Pure*.lean`, `run_refine`) stay
unchanged. A new file `Fn/T3Refine/ModelCE.lean` defines the changed functions with suffix `E`
(`buildE`, `trivSplitE`, `trivCellsE`, `relinkE`, `ntCellsE`, `passE`, `loopE`, `runE`), reusing
every unchanged one (`cellEnd`, `split`, `members`, `ntCell`, `scan`, `place`, `copy`, `pick`, ...).
`runE` is related to `run` by a simulation (states equal but for `count` off the list slots,
plus EndInv), which gives `run_refineE` from `run_refine`.

## Revision (88143072): ELF ef354d36

- CP found that CT3 as first written (33294b63) is false against RefineContract: `active` may
  hold a non-start `split1`, and then `count[split1+1]` is not its cell end (counterexample
  `~/track3-scratch/cp/ce/Cex.lean`). The load at `.Lsplit2_done` is now taken only when
  `split1 = 0 || ptn[split1-1] <= level`; otherwise the bottom-tested scan `.Lsplit2`. ModelCE's
  `split2E` follows.
- `.Lt_test` tests the row bit by `mov (row word); shl %cl; test; jns` (no `movabs`), to fit the
  extra bytes in the t3_refine slot (a first version without the `test` was wrong: `shl` by 0
  leaves the flags).
- ELF `~/track3-scratch/c3/build-4/dense`, sha
  `ef354d36faaabc78967b85ee731303a1dc2f2975c1d4afeb551a7f31d695fb80`; t3_refine ends 0x40a03d.
  outcheck 149/149; decoder 0 disagreements (10480 instructions, whole and 62 regions); randtest
  seeds 1, 2, 3 x 120 vs 8f340347 identical. Counts vs 8f340347 (`c3/counts-4.json`):
  instructions 1.129 / 1.123, cycles 1.133 / 1.120 (the split2 fix alone, `c3/build-2`:
  cycles 1.087 / 1.073, host noise included).
