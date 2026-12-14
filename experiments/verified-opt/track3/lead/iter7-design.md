# Iteration 7 (TL): count loop without the bucket, tally on split

Branch `t3/dn` (worktree `~/track3-scratch/wt-dn`), asm commit `bf427b5b` on top of iteration 6
(CT3, ELF ef354d36). Approved by the coordinator as dense iteration 7. RefineContract unchanged;
statement and Final diffs must stay empty.

## Asm (frozen)

ELF `~/track3-scratch/dn/build5/dense`, sha256
`a105feec006a362f615ce7f33c05ae81a2a5d7993942e189efb0a62e3ee72db5`.
- t3_refine 0x4098c0..0x40a068 (grew by 43 bytes from 0x40a03d). The later routines move by +0x40
  (as in iteration 5): t3_pad0 0x40a068, t3_targetcell 0x40a080, t3_pad1 0x40a37d,
  t3_isautom 0x40a380, t3_pad2 0x40a430, t3_refa 0x40a440, t3_free 0x40a585.
- outcheck 149/149; decoder 0 disagreements (10489 instructions, whole and 62 regions); randtest
  seeds 1, 2, 3 x 120 vs ef354d36 identical.
- Counts vs ef354d36: `~/track3-scratch/dn/counts5.json` (stand-in without the bucket[bmin]
  store, build1: cycles 1.052 / 1.057; with it, build4: 1.0485 / 1.0515).

## What changes (C of the asm), region N only

Old (CT3), per member `i` of a nonsingleton cell `[cell1, cell2]`:
`cnt = ...; if (i == cell1) { count[i] = bmin = bmax = cnt; bucket[cnt] = 1; } else
{ while (bmin > cnt) bucket[--bmin] = 0; while (bmax < cnt) bucket[++bmax] = 0; ++bucket[cnt];
count[i] = cnt; }` (one loop, the mode test `S_MODE` per member).

New:
```c
bmin = 0x7fffffff; bmax = -1;
if (pair) for (i = cell1; i <= cell2; ++i) { cnt = bit(v1) + (v2 != v1 && bit(v2));      /* .Ln_pelem */
                                           count[i] = cnt; bmin = min(bmin, cnt); bmax = max(bmax, cnt); }
else      for (i = cell1; i <= cell2; ++i) { cnt = window popcount;                       /* .Ln_welem/.Ln_word */
                                           count[i] = cnt; bmin = min(...); bmax = max(...); }
/* .Ln_counted */
if (bmin == bmax) { bucket[bmin] = cell2 + 1 - cell1; /* then the old kNMash code */ }
else { for (j = bmin; j <= bmax; ++j) bucket[j] = 0;        /* .Ln_zero */
       for (i = cell1; i <= cell2; ++i) ++bucket[count[i]];  /* .Ln_tally */
       /* then the old .Ln_groups code */ }
```
Key fact: the resulting `(count, bucket, bmin, bmax)` is **exactly** `Model.members`'s result.
`members` changes `bucket` only inside the final `[bmin, bmax]`, where it holds the histogram of
the counts; in the unsplit case that is `bucket[bmin] = cell size`, which the new store
reproduces. So **the model, ModelCE, SegsE, NcSegs's `SegNcCount` statement and every
downstream proof are unchanged**; only `seg_ncCount` (NcCount.lean, NcCountBlocks.lean) is
re-proved for the new code, plus the index remap of everything after `.Ln_split` and the
+0x40 move of t3_targetcell, t3_isautom and t3_refa (iteration 5's pattern, `R5-refine-t1.md`).

Registers in the count loops: r8 i, r9 cell2, r10 bmin, r11 bmax, rax cnt, rcx/rdx/rsi scratch,
rdi bucket (unchanged from `.Ln_split`), Map N's rbx/r13/r15/rbp. Frame and stack unchanged.

## Agents

- D1 (`t3/d1`, `~/track3-scratch/wt-d1`, Lake `~/track3-scratch/d1lean`): L0 from a105feec,
  T3Prog and the Progs of T3Targetcell/T3Isautom/T3Refa, address literals of the moved routines
  (`targetcellA`, `isautomA`, `refineA`, ...), the index remap in T3Refine; everything but
  `seg_ncCount` building. Phase-1 marker `~/track3-scratch/d1/PHASE1` (commit hash with the
  new L0, T3Prog and NcSegs indices).
- D2 (from D1's phase-1 commit): `seg_ncCount : SegNcCount` for the new code.
- Then lead: merge, `lake build Track4.Fn.DenseDispatch Track4.Fn.Harness.Entry`, build.sh,
  receipt, layout-iter7.txt, check_trust.
