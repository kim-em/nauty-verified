# Sparse iteration 1: `t3s_targetcell` (design, binding for the model and plumbing agents)

Written by agent SA (track 3, sparse) on 2026-12-14. Read `lead/BRIEF.md` and
`lead/iter2-design.md` (the dense template) first. `T3` = `experiments/verified-opt/track3`,
`P` = `experiments/verified-opt/track4/proof`. Branch `t3/sa`
(worktree `~/track3-scratch/wt-sa`), scratch `~/track3-scratch/sa`.

## 0. Measurements behind the design (sparse iteration 0, ELF `d00cf1f9`)

`perf record -e cycles:u` over the 149 `.sparse.in` inputs (`~/track3-scratch/sp/perf-s0.data`):
refine_sg 43.9%, targetcell_sg 24.4%, sortints 9.3%, nv_write 6.1%, cheapautom_sg 3.9%.
Inside gcc's targetcell_sg (0x409610), the cycles go to bestcell_sg's two neighbour passes:
- HITS pass 0x4098d8..0x4098f0, about 37%;
- COUNT pass 0x4098f8..0x409922, about 50%;
- the scan, about 10%.

An instrumented C copy of nausparse.c (`~/track3-scratch/sa/cstat/nausparse_stat.c`, the
algorithm below plus counters) gives these totals over the 149 inputs:
- 82463 bestcell calls; the scan runs over 100.6M positions, 63.4M of them singletons.
- 4.94M nonsingleton cells:
  - 1.88M are counted;
  - 2.18M are skipped by the degree bound;
  - 0.88M are cut by the `maxcnt >= nnt` stop.
- 188.3M neighbour visits in the counted cells:
  - 96.8M are singletons;
  - 15.3M are hits of a cell other than the previous neighbour's cell;
  - 15.3M are pushes.
  So most nonsingleton hits repeat the previous hit's cell, which is what the run count uses.
- A further bound (stop a count once `hc + remaining <= maxcnt`) would save only 2.27M visits
  (1.2%). Rejected.

## 1. Placement and dispatch

- `T3/asm/t3s.s`: `t3s_targetcell` at **0x40d730..0x40d98b** (603 bytes; `.globl`, `@function`,
  so it is its own chunk), then `t3s_free` (`.p2align 4`, 0x40d990) with the filler
  `.nops 0x410c85 - 0x40d730 - (. - t3s_targetcell), 11`, which ends exactly at 0x410c85.
- `T3/asm/nausparse.s`: in `dispatch_sparse` (`.data` 0x4140a0), slot 6
  (`targetcell`, 0x4140d0) is `.quad t3s_targetcell` instead of `.quad targetcell_sg`.
- gcc's `targetcell_sg` (0x409610) stays in place as dead code. It is also the guard's
  fallback target.
- `layout-sparse.txt` differs from `layout-sparse-iter0.txt` only in F's ranges and in the
  new `.data` range 0x4140d0..0x4140d2 (the slot). The ELF header, `.eh_frame` tail and
  schreier's zeroed jump tables are as in iteration 0.

Label addresses (from `as -L`; the asm is the authority):

| label | addr | label | addr | label | addr |
|---|---|---|---|---|---|
| entry (G) | 0x40d730 | `.Lsc_S` | 0x40d7e8 | `.Lsc_N` | 0x40d8dc |
| `.Lsc_H_yes` | 0x40d789 | `.Lsc_cell` | 0x40d801 | `.Lsc_Nnext` | 0x40d8f4 |
| `.Lsc_H_no` | 0x40d78d | `.Lsc_fill` | 0x40d811 | `.Lsc_new` | 0x40d8fb |
| `.Lsc_F` | 0x40d795 | `.Lsc_scanned` | 0x40d834 | `.Lsc_flush` | 0x40d918 |
| `.Lsc_F_none` | 0x40d7a5 | `.Lsc_cells` | 0x40d841 | `.Lsc_K0` | 0x40d91c |
| `.Lsc_F_found` | 0x40d7a8 | `.Lsc_Z` | 0x40d84b | `.Lsc_K` | 0x40d937 |
| `.Lsc_B` | 0x40d7ac | `.Lsc_C` | 0x40d872 | `.Lsc_full` | 0x40d948 |
| | | `.Lsc_N0` | 0x40d8af | `.Lsc_cmp` | 0x40d958 |
| | | `.Lsc_first` | 0x40d8c6 | `.Lsc_Cnext` | 0x40d963 |
| | | | | `.Lsc_best` | 0x40d96f |
| | | | | `.Lsc_ret` | 0x40d97b |
| | | | | `.Lsc_old` | 0x40d986 |

## 2. Contract, statics, guard, stack

- **Contract.** `TargetcellSgC entry G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra`
  (`P/Track4/Lib/SparseDispatch.lean`), unchanged, at `entry = 0x40d730`.
  - Arguments: `rdi` sg (the `sparsegraph *`), `rsi` lab, `rdx` ptn, `ecx` level, `r8d` tc_level,
    `r9d` digraph (ignored, as gcc does), `8(%rsp)` hint, `16(%rsp)` m (unused), `24(%rsp)` n.
    The stack ints are read as `movslq` of their low 4 bytes.
  - Memory: `TArgsS`, that is `SgAt sg L G ⋆ PartAt … ⋆ NausparseAt snSz sn ⋆ HeapS ⋆ R`.
  - Result: `rax.setWidth 32 = Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint`.
  - The fast path calls nothing and never touches `HeapS`, `R`, `snwork`, the marks, `lab`,
    `ptn` or the graph (only reads).
- **sparsegraph fields** read: `v = 8(%rdi)`, `d = 24(%rdi)`, `e = 32(%rdi)`.
- **nausparse.c statics** (absolute disp32, never RIP-relative; `nausparseBase` 0x4343b0 +
  `NausparseF.off`):

  | static | addr | static | addr |
  |---|---|---|---|
  | work4_sz | 0x4343c0 | work4 | 0x4343c8 |
  | work3_sz | 0x4343d0 | work3 | 0x4343d8 |
  | work2_sz | 0x4343e0 | work2 | 0x4343e8 |
  | work1_sz | 0x4343f0 | work1 | 0x4343f8 |

  Roles: `work1` holds `START` at `work1[0 .. n/2)` and `SIZE` at `work1 + n/2`. `work2` is
  `NNTCELL`. `work3` holds `HITS` at `work3[0 .. n/2)` and `STACK` at `work3 + n/2`. `work4`
  is `FIRST`, at `work4[0 .. nnt)`.
- **Frame conditions the contract needs.**
  - `HitsAt` (work3): every one of the `work3_sz` ints must be in `[0, 2^31)` at exit. The
    routine writes to work3 only `0` (Z, K), `HITS[cur] + run` (a count of at most `di ≤ n`)
    and `STACK` entries (cell indices `< n/2`). So the invariant is kept, with `HITS[0 .. nnt)`
    back to 0 after each cell.
  - `DynBlock16` (work4): the pointer is unchanged. Contents are irrelevant.
  - `DynBlock` (work1, work2): contents are irrelevant.
- **Guard G**, before any write except `rax` and the flags: `movslq 24(%rsp), %rax` (n), then
  `cmpq work{1,2,3,4}_sz, %rax; ja .Lsc_old` (unsigned 64-bit; `n > 0` is sign-extended, so
  this is gcc's `(size_t)n > work_sz` DYNALLOC test). `.Lsc_old: jmp 0x409610` runs gcc's
  targetcell_sg with the entry state, and that copy allocates the blocks. Proof: the
  `Plumb.GuardMem`/`contract_of_guard` pattern of the dense routines, restated for
  `TargetcellSgC` (the old routine's spec is `Track4.Sp.Fn.sparse_targetcell_sg_spec`).
  - After the first `refine_sg` of a process, all four blocks have size ≥ n, so the guard
    always passes.
  - The fallback was tested: a build with the first `ja` replaced by `jmp` (every call falls
    back) gives outcheck 149/149.
- **Stack**: H and F use no stack. B pushes `rbx rbp r12 r13 r14 r15` (48 bytes below the
  return address) and pops them in reverse before `ret`, with no `sub` and no calls. 48 ≤
  `targetcellSgD` = 152. The fallback is a tail jump at the entry `rsp`, so the old routine
  has its own 152. No xmm register is used (SysV.Ret constrains only the GPRs).

## 3. Reference C (the asm implements exactly this, loop by loop)

All index variables are 64-bit in the asm (`rax`, `r12`, …). `maxcnt` is a signed 64-bit
value that starts at −1. `c`, `cur` and `k` are sign-extended ints. The comment on each loop
names its head label.

```c
int t3s_targetcell(sparsegraph *g, int *lab, int *ptn, int level, int tc_level,
                   boolean digraph, int hint, int m, int n)
{
    /* G */
    if (!((size_t)n <= work1_sz && (size_t)n <= work2_sz && (size_t)n <= work3_sz
          && (size_t)n <= work4_sz)) goto old_targetcell_sg;          /* jmp 0x409610 */
    /* H */
    if (hint >= 0 && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level)) return hint;
    /* F */
    if (level > tc_level) {
        for (i = 0; i < n && ptn[i] <= level; ++i) {}                 /* .Lsc_F */
        return i == n ? 0 : i;
    }
    /* B: bestcell_sg.  push rbx, rbp, r12..r15 */
    START = work1; SIZE = work1 + n/2; NNTCELL = work2; FIRST = work4;
    /* S: the scan (n > 0, so the first test is skipped) */
    i = 0; nnt = 0;
    do {                                                              /* .Lsc_S */
        if (ptn[i] > level) {                                         /* .Lsc_cell */
            START[nnt] = i; FIRST[nnt] = lab[i]; j = i;
            do { NNTCELL[lab[j]] = nnt; ++j; } while (ptn[j-1] > level);   /* .Lsc_fill */
            SIZE[nnt] = j - i; ++nnt; i = j;
        } else {
            NNTCELL[lab[i]] = n; ++i;
        }
    } while (i < n);
    if (nnt == 0) return n;
    /* Z */
    HITS = work3; STACK = work3 + n/2;
    i = 0; do { HITS[i] = 0; } while (++i < nnt);                     /* .Lsc_Z */
    /* C: the cells */
    i = 0; maxcnt = -1; best = 0;
    do {                                                              /* .Lsc_C */
        if (maxcnt >= nnt) break;
        k = FIRST[i]; di = d[k];
        if (di > maxcnt) {
            ep = e + v[k]; hc = 0; t = di;
            if (t > 0) {
                do {                                                  /* .Lsc_N0 */
                    c = NNTCELL[*ep++];
                    if (c != n) goto first;
                } while (--t > 0);
                goto K;
            first:                                                    /* .Lsc_first */
                STACK[0] = c; hc = 1; cur = c; run = 1;
                if (--t > 0)
                    do {                                              /* .Lsc_N */
                        c = NNTCELL[*ep++];
                        if (c != n) {
                            if (c == cur) ++run;
                            else {                                    /* .Lsc_new */
                                HITS[cur] += run; cur = c; run = 1;
                                if (HITS[c] == 0) STACK[hc++] = c;
                            }
                        }
                    } while (--t > 0);                                /* .Lsc_Nnext */
                HITS[cur] += run;                                     /* .Lsc_flush */
            }
        K:  cnt = 0;                                                  /* .Lsc_K0 */
            if (hc > 0) {
                h = 0;
                do {                                                  /* .Lsc_K */
                    c = STACK[h];
                    if (HITS[c] < SIZE[c]) ++cnt;
                    HITS[c] = 0;
                } while (++h < hc);
            }
            if (cnt > maxcnt) { best = i; maxcnt = cnt; }             /* .Lsc_cmp */
        }
    } while (++i < nnt);                                              /* .Lsc_Cnext */
    return START[best];                                               /* .Lsc_best */
}
```

Notes on the asm's freedom (the model follows the asm):
- `HITS[cur] += run` is one `addl r11d, (r9,rbp,4)`.
- The asm recomputes `SIZE = work1 + n/2` from the static in `.Lsc_K0`, because `r11` holds
  `run` during N. It does so only when `hc > 0`.
- The comparisons on ptn are signed 32-bit (`cmpl %esi, (…)`). That is exact because
  `ptn[x] < 2^31` and `level < 2^31`. `HITS[c] < SIZE[c]` is a signed 32-bit compare; both
  values are in `[0, n]`.

## 4. Why it equals `Sparse.targetcell`

- **G, H and F** are gcc's code and the dense iteration 2's code. H is Hex's first `if`; F is
  `((List.range n).find? (ptn[·] > level)).getD 0`.
- **B equals `Sparse.bestcell`.** B is exactly track 2's `bestcell_sg_core`, with three local
  changes. Track 2 proved its model equal to Hex (pure, CompCert-free):
  `opt-track2-sg:NautyVerified/Proofs/Sparse/BestcellSgCore/{Model,Hex}.lean`,
  `run_bestcell : RunHex`. Track 2's model and its pure lemmas (`list_joins`, `joins_zero`,
  `countAt_le`, `bestAt_skip`, `bestAt_succ`, `bestAt_choose`) are the layer to port. Those
  lemmas live in `Proofs/Sparse/Bestcell/Count.lean`, which imports Clight, so the pure ones
  must be extracted. Track 2's Kraken proof of its asm (`opt-track2-sg:experiments/hybrid/Bs*.lean`,
  4.0k lines, including the run count in `BsHits`/`BsCount`) is the template for the block
  proofs. The argument, in short:
  1. **The scan** finds the nonsingleton cells in order: `START`, `SIZE`, and `NNTCELL[v]` = the
     cell index of `v`, or `n` for a singleton (`lab` is a permutation, so every vertex is
     written). `nnt ≤ n/2`, because each nonsingleton cell has ≥ 2 positions. So `START`,
     `SIZE`, `HITS` and `STACK` (≤ nnt entries) fit in their halves.
  2. **One count.** With `HITS = 0` on the cells, the hit pass plus the stack pass compute
     `#{cells x : 0 < hits_x < SIZE[x]}`, which is Hex's `count` for that cell. Hex's second
     neighbour pass visits the same cells: it counts each hit cell once and resets its hits.
     The stack holds each hit cell once, in order of first hit. The order does not matter,
     since `count` is a number. The pass leaves `HITS = 0` on the cells again.
  3. **The run count.** In N, the C's `HITS_C[x]` equals `HITS[x] + (x == cur ? run : 0)`. On
     a new cell `c ≠ cur`, `HITS[c]` in memory is exact, so the push test `HITS_C[c] == 0` is
     the memory test. After `.Lsc_flush`, `HITS = HITS_C`. This bridge belongs either to the
     model (a lemma from the run-count loop to track 2's `hitPass`) or to the Kraken proof, as
     track 2 did.
  4. **Skip and stop.** A cell's count is at most its number of distinct hit cells, which is
     ≤ `di` and ≤ `nnt`. With a strict `>`, a skipped cell (`di ≤ maxcnt`) or a cut-off one
     (`maxcnt ≥ nnt`) cannot become the best (`countAt_le`, `bestAt_skip`).
  5. **The best.** `maxcnt = −1`, `best = 0`, strict `>`, is the first cell of greatest count.
     The first cell always gets counted (`di ≥ 0 > −1`), and this matches Hex's `best := 0`,
     `maxcnt := 0`, `count > maxcnt` (`bestAt_choose`). The result is `START[best]`, or `n`
     when `nnt = 0`.
- **Differences from track 2's model** (the model agent changes these and nothing else):
  - (a) **FIRST cache.** The scan writes `FIRST[nnt] = lab[i]` (`work4`), and C reads
    `k = FIRST[i]` instead of `lab[START[i]]`. Invariant: `FIRST[c] = lab[START[c]]` for
    `c < nnt`.
  - (b) **Z clears only HITS.** Track 2's `zero` also clears COUNT (`w4`); here there is no
    COUNT.
  - (c) **The run count is in the asm.** Track 2's model does not have it; its Kraken proof
    bridges it.
  - Track 2's loops are unrolled by 2 (scan, fill, N); here none is. Unrolling measured no
    gain (§7).

## 5. Register and frame map

At every loop head the registers not listed are as at the previous head of the same phase.
`[rsp]..[rsp+40]` hold the saved r15, r14, r13, r12, rbp and rbx, and `[rsp+48]` holds the
return address.

| phase | registers |
|---|---|
| G | rax n (sign-extended); the entry state otherwise |
| H | rax n, r9 hint (sign-extended) |
| F (`.Lsc_F`) | rax n, r9 i, rdx ptn, ecx level |
| S (`.Lsc_S`, `.Lsc_fill`) | rdi g, rbp lab, r9 ptn, esi level, rcx n, r10 START, r8 NNTCELL, r13 FIRST, r11 SIZE, rax i/j, rbx cell start, r12 nnt, rdx scratch |
| Z (`.Lsc_Z`) | r9 HITS, rax i, r12 nnt |
| C (`.Lsc_C`) | rdi g, rcx n, r8 NNTCELL, r9 HITS, r10 STACK, r12 nnt, r13 i, r14 maxcnt, r15 best; rax k, rdx di |
| N0/N | rsi ep, rdx t (remaining neighbours), rax c, rbx hc, rbp cur, r11d run |
| K (`.Lsc_K`) | r11 SIZE, rsi h, rbx hc, rbp cnt, rax c, edx HITS[c] |
| exit | rax result; pops; ret |

## 6. Blocks and loops, with the invariant at each loop head

Write `n' = n/2` (floor). "Cells-so-far" means the nonsingleton cells of the partition at
`level` that start below `i`, numbered in order.

1. **G** (entry → `.Lsc_old` or H). Nothing is written except rax and the flags.
2. **H** (→ `ret` with `rax = hint`, or `.Lsc_H_no`). `.Lsc_H_no` → F or `.Lsc_B`.
3. **F loop** `.Lsc_F`. Invariant: `0 ≤ i ≤ n` and `ptn[x] ≤ level` for every `x < i`.
   Exits: `i = n` → return 0; `ptn[i] > level` → return i.
4. **B prologue** `.Lsc_B`: 6 pushes and the register set-up. Then `i = nnt = 0`.
5. **Scan loop** `.Lsc_S`. Invariant:
   - `0 ≤ i < n`, and `i` is a cell start;
   - `nnt` = the number of cells-so-far, and `2·nnt ≤ i`;
   - for each `c < nnt`: `START[c]` = its start, `SIZE[c]` = its size, `FIRST[c]` =
     `lab[START[c]]`;
   - for each position `p < i`: `NNTCELL[lab[p]]` = the index of `p`'s cell if it is
     nonsingleton, else `n`.

   Exits: back edge, `.Lsc_cell`, `.Lsc_scanned`.
6. **Fill loop** `.Lsc_fill` (entered from `.Lsc_cell` with `ptn[i] > level`). Invariant:
   - `rbx = i < n`, `i ≤ j < n`, `ptn[x] > level` for `x ∈ [i, j)`;
   - `NNTCELL[lab[p]] = nnt` for `p ∈ [i, j)`;
   - `START[nnt] = i`, `FIRST[nnt] = lab[i]`;
   - the scan invariant for positions `< i`.

   It ends when `ptn[j] ≤ level`, with `j + 1 ≤ n`, because `ptn[n-1] ≤ level` (`PartOk`).
   Then it stores `SIZE[nnt]` and increments `nnt`. `i := j + 1` continues the scan, or ends
   it at `n`.
7. **`.Lsc_scanned`**: `nnt = 0` → return n.
8. **Zero loop** `.Lsc_Z`. Invariant: `0 ≤ x < nnt` and `HITS[y] = 0` for `y < x`.
9. **Cell loop** `.Lsc_C`. Invariant:
   - `0 ≤ i < nnt`;
   - `HITS[0 .. nnt) = 0`, and the scan's facts hold (`nnt ≤ n'`);
   - `(best, maxcnt)` is what Hex's loop has after cells `0 .. i−1`, with the −1 start. That
     is, for `i > 0`, `maxcnt = max_{x<i} count(x)` and `best` = the first `x < i` reaching
     it.

   Exits: `.Lsc_best` (`maxcnt ≥ nnt`, or `i + 1 = nnt`).
10. **N0 loop** `.Lsc_N0`. Invariant:
    - `ep = e + v[k] + (di − t)`, `0 < t ≤ di`;
    - every neighbour seen so far is a singleton, `hc = 0`, `HITS[0 .. nnt) = 0`.
11. **N loop** `.Lsc_N`. Invariant:
    - `ep = e + v[k] + (di − t)`, `0 < t < di`;
    - with `HITS_C` = the C model's hits after the `di − t` seen neighbours,
      `HITS_C[x] = HITS[x] + [x = cur]·run`, with `run ≥ 1` and `cur` a cell
      (`0 ≤ cur < nnt`);
    - `STACK[0 .. hc)` are distinct, and they are exactly the `x` with `HITS_C[x] > 0`, in
      order of first hit;
    - `hc ≤ nnt` (pushes happen only on unhit cells).

    `.Lsc_new` and `.Lsc_Nnext` are joins inside the body, not loop heads.
12. **Stack loop** `.Lsc_K`. Invariant:
    - `0 ≤ h < hc`;
    - `cnt = #{h' < h : hits_{STACK[h']} < SIZE[STACK[h']]}`, where `hits` is `HITS` as
      `.Lsc_K0` found it;
    - `HITS[STACK[h']] = 0` for `h' < h`, and `HITS` is otherwise unchanged.
13. **`.Lsc_cmp` / `.Lsc_Cnext`**: the best update, then `++i`.
14. **Exit** `.Lsc_best` / `.Lsc_ret`: `rax = START[best]` (or `n`); 6 pops; `ret`.

Proof-shaping choices:
- All pointer and index arithmetic is 64-bit.
- There is no shift by `cl` (`shrq $1` is an immediate shift and its flags are not read).
- Every jcc stays inside the chunk. The one out-of-chunk branch is `jmp 0x409610`.
- Statics are read by absolute disp32 (`movq 0x4343f8, %r10`).
- Loops are bottom-tested `do … while` loops with a single head each.

## 7. Measurements

`counts.py … sparse <d00cf1f9> <candidate> --rounds 3` (user-mode, min of 3 runs per instance;
ratios base/candidate, above 1 = faster; outputs byte-identical on all 149):

| candidate vs base | ELF | cycles total / paired geomean | instructions total / paired geomean |
|---|---|---|---|
| **v1 (this design) vs d00cf1f9** | `9adfdb0e…` | **1.193 / 1.139** | 1.127 / 1.097 |

Variants measured against v1 (≈ ±2% cycle noise on this loaded host: an instruction-identical
variant measured 0.981 / 0.998). Each was rejected:

| variant | cycles | instructions |
|---|---|---|
| N with branchless singletons (`cmovae` + `adc`, no singleton branch) | 0.999 / 1.002 | 0.989 / 0.997 |
| N unrolled by 2 (track 2's shape) | 1.001 / 1.003 | 1.003 / 1.001 |
| scan unrolled by 2 | 0.981 / 0.998 | 1.000 / 1.000 |
| no run count (`++HITS[c]` in memory, push on 0) | 0.982 / 0.997 (reverse order: v1 vs it 1.019 / 1.005) | 0.996 / 1.000 |

The run count is kept: it is worth about 1.8% of total cycles (mostly on the large instances)
and track 2 has a Kraken proof of it. v1 against itself measures 0.999 / 1.002.

Profile of v1 (`~/track3-scratch/sa/perf-1.data`): t3s_targetcell takes 10.6% of the cycles
(gcc's took 24.4%). refine_sg is 51.7% and sortints 10.9%. Inside t3s_targetcell, N takes
about 61%, the scan 27%, K 5% and N0 4%.
