# Sparse iteration 2: `t3s_sortints` (design, binding for the model and proof)

Written by agent SS (track 3, sparse) on 2026-12-14. Read `lead/BRIEF.md`, ARCHITECTURE.md §3
(amendment 2a) and `lead/sp-refine-survey.md` (agent SR, candidate C1) first.
`T3` = `experiments/verified-opt/track3`, `P` = `experiments/verified-opt/track4/proof`.
Branch `t3/ss` (worktree `~/track3-scratch/wt-ss`), scratch `~/track3-scratch/ss`.
Base: iteration 1 (opt/track3 6041b73e, sparse ELF `9adfdb0e`).

## 0. Why

Profile of iteration 1 (SA, `sa/perf-1.data`): refine_sg 51.7%, sortints 10.9%,
t3s_targetcell 10.6%. The hot calls are refine_sg's two `sortints(HITCELL, hitcells)` (SR's
counts; sortlists_sg's call keeps the old routine). SR measured (native harness,
`sr/nat`) that about 70% of the sort time is in calls with more than 50 elements, where
sorttemplates' quicksort costs 30-78 cycles per element. The `HITCELL` entries are distinct
cell starts in `[0, n)`, so a bitmap sort over their value window does the job in a few
instructions per element. SR's transplant measured 1.072 / 1.033 over iteration 0.

## 1. Placement and redirect

- `T3/asm/t3s.s`, after `t3s_targetcell` and its unchanged `.p2align 4` (so chunk 070 is
  byte-for-byte iteration 1's, [0x40d730, 0x40d990), 201 directives):
  - `t3s_pad0` [0x40d990, 0x40d9c0): `.nops` up to the next 64-byte boundary, its own symbol
    (and chunk). It is **not** `.p2align 6`: an alignment directive raises `t3s.o`'s section
    alignment to 64, the linker then moves F's start from 0x40d730 to 0x40d740, and the code
    segment grows by 16 bytes (seen in the first build). The `.nops` expression is
    `(0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f`.
  - `t3s_sortints` [0x40d9c0, 0x40daa7), 231 bytes, 75 directives, `.globl`, `@function` (its own
    chunk, chunk072 of the L0).
  - `t3s_free` from 0x40daa7: the filler, still `.nops 0x410c85 - 0x40d730 - (. - t3s_targetcell), 11`,
    ending exactly at 0x410c85.
- `T3/asm/nausparse.s` lines 5526 and 5533: `call sortints` → `call t3s_sortints`. Both stay
  `e8 rel32` (5 bytes), at the same addresses. sortlists_sg's `call sortints` (line 6027) is
  unchanged. gcc's `sortints` (0x408000, chunk045) stays in place: it is the fallback target.
- **Layout diff vs iteration 1** (ELF `9adfdb0e` → `350e707b`; the same for the earlier `c661b410`, compared over the loaded file
  bytes 0..0x14120): F, plus exactly these 8 displacement bytes (amendment 2a), plus the ELF
  header's `e_shoff` low byte (file offset 0x28, `48 → 88`: the section table moves because
  `.symtab`/`.strtab` hold two more symbols; a section-table field, allowed by ARCHITECTURE §2).

  | instr (refine_sg) | field | old bytes | new bytes | old target | new target |
  |---|---|---|---|---|---|
  | 0x40bbdb `call` (C `.L1087`, trivial splitter; Calls `c1144`, index 1144) | 0x40bbdc..0x40bbdf | `20 c4 ff ff` (−15328) | `e0 1d 00 00` (+7648) | 0x408000 | 0x40d9c0 |
  | 0x40bbf7 `call` (C `.L1081`, nontrivial splitter; Calls `c1151`, index 1151) | 0x40bbf8..0x40bbfb | `04 c4 ff ff` (−15356) | `c4 1d 00 00` (+7620) | 0x408000 | 0x40d9c0 |

  `layout-sparse.txt` (which is against track 4) gains exactly the two ranges
  `0x40bbdc..0x40bbe0` and `0x40bbf8..0x40bbfc` and otherwise differs from iteration 1's only
  inside F.

Label addresses (from `as -L`):

| label | addr | label | addr |
|---|---|---|---|
| entry `t3s_sortints` | 0x40d9c0 | `.Lsi_s` (set loop) | 0x40da32 |
| `.Lsi_ret` | 0x40d9d6 | `.Lsi_w` (word loop) | 0x40da65 |
| `.Lsi_big` | 0x40d9d7 | `.Lsi_b` (bit loop) | 0x40da7d |
| `.Lsi_mm` (min/max loop) | 0x40d9e4 | `.Lsi_wn` | 0x40da9b |
| `.Lsi_z` (zero loop) | 0x40da1a | `.Lsi_old` (`jmp 0x408000`) | 0x40daa2 |

## 2. Contract, scratch, stack

- **Contract**: `SortintsC entry p X start len R ra` (`P/Track4/Sp/Fn/SortStmt.lean`), unchanged,
  at `entry = 0x40d9c0`. What it gives and demands:
  - pre: `SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ R) ra t` with `sortD = 720`;
    `rdi = p + 4·start`; `rsi.setWidth 32 = len` (the upper half of `rsi` is unspecified);
    `start + len ≤ X.size`, `len < 2^31`; every segment entry `X[i] < 2^31`; `4 ≤ p`,
    `p + 4·X.size ≤ 2^47`.
  - post: `os' = os`, and some `Z` with `Z.size = X.size`, `Z` = `X` outside the segment, the
    segment of `Z` = `sortCells` of the segment of `X`, and `SysV.Ret sortD (CellsAt … Z … ⋆ R)`.
  - `sortCells xs = (Hex.List.sort xs.toList (· ≤ ·)).toArray`, that is `List.mergeSort`
    (`HexBasic/Sort.lean`, `sort_eq`). It is defined for lists with repeats too. Hex proves
    `sortCells_perm` (a permutation) and `sortCells_order` (`Pairwise (· ≤ ·)`)
    (`HexGraphIso/Nauty/Sparse/TouchSort.lean`).
  - **What the contract does not give**: distinctness of the segment, and any bound on its
    values below `2^31` (so no bound on the window). Both are therefore checked at run time,
    and either failure tail-jumps to the old sortints. In the search neither happens on the
    149 inputs with n ≤ 4096: `HITCELL` holds distinct cell starts (`vmark1` first-touch).
- **Fallback**: `.Lsi_old: jmp 0x408000`, reached (a) when the window is wider than 64 words,
  (b) on the first repeated value. At both points nothing has been written except `rax rcx rdx
  r8 r9 r10 r11`, the flags and the stack bytes below `rsp`; `rdi`, `rsi`, `rsp`, the
  callee-saved registers, `X` and `R` are as at entry. So the entry precondition still holds
  (Reserve's content is arbitrary) and the old routine's `SortintsC` at `sortintsA`
  (`Track4.Sp.Fn.Sortints.sortints_spec`) gives the post. It is a tail jump at the entry `rsp`,
  so the old routine has its own 720 bytes.
- **Stack**: the bitmap `B[0 .. W)` is the 8-byte words at `rsp − 512 + 8j`, `W ≤ 64`, all inside
  `Reserve 720 rsp` = `[rsp − 720, rsp)`. No push, no `sub rsp`, no call. No xmm register.
- **No other memory**: only `X`'s segment (written in the k = 2 swap and the extraction) and
  the bitmap. No statics.

## 3. Reference C (the asm implements exactly this, loop by loop)

`uint64` variables are 64-bit registers. Values are loaded with `movl` (zero-extension), and
every compare is 64-bit unsigned (`cmpq`, `ja/jb/jbe`, `cmova/cmovb`). `k` is compared as a
32-bit unsigned (`cmpl $2, %esi`). Each loop is a bottom-tested `do … while` with one head
(named in the comment).

```c
void t3s_sortints(int *x, int k)                 /* rdi x, esi k */
{
    uint64 B[64];                                /* rsp - 512 */
    if ((unsigned)k < 2) return;                 /* k <= 1 */
    if ((unsigned)k == 2) {
        uint64 a = (unsigned)x[0], b = (unsigned)x[1];
        if (a > b) { x[0] = b; x[1] = a; }
        return;
    }
    uint64 n = (unsigned)k;                      /* r8 */
    uint64 lo = (unsigned)x[0], hi = lo;         /* rax, rdx */
    uint64 i = 1;                                /* rcx */
    do {                                         /* .Lsi_mm */
        uint64 v = (unsigned)x[i];
        if (lo > v) lo = v;
        if (hi < v) hi = v;
        ++i;
    } while (i < n);
    uint64 base = lo & ~63UL;                    /* rax */
    uint64 wm1 = (hi - base) >> 6;
    if (wm1 > 63) { sortints(x, k); return; }    /* tail jump, (a) */
    uint64 W = wm1 + 1;                          /* r10 */
    uint64 c = 0;
    do { B[c] = 0; ++c; } while (c < W);         /* .Lsi_z */
    i = 0;                                       /* r11 */
    do {                                         /* .Lsi_s */
        uint64 off = (unsigned)x[i] - base;      /* rcx, < 64 W */
        uint64 w = off >> 6;                     /* rdx */
        uint64 bit = 1UL << (off & 63);          /* r9 (shl by cl: the count is masked) */
        uint64 *bw = &B[w];                      /* rcx = leaq -512(%rsp,%rdx,8) */
        if (*bw & bit) { sortints(x, k); return; }    /* tail jump, (b) */
        *bw |= bit;
        ++i;
    } while (i < n);
    /* i == n */
    uint64 d = W;                                /* rdx: the word is B[d-1] */
    do {                                         /* .Lsi_w */
        uint64 word = B[d - 1];                  /* r9 */
        if (word != 0) {
            uint64 vb = base + 64 * (d - 1);     /* rsi */
            do {                                 /* .Lsi_b */
                uint64 b = 63 - clz(word);       /* bsr: the highest set bit */
                --i;
                x[i] = (int)(vb + b);
                word ^= 1UL << b;
            } while (word != 0);
        }
        --d;                                     /* .Lsi_wn */
    } while (d != 0);
}
```

The matching Lean model (`Track3.SpSortints.Model`) is a function on `List Nat` with the same
four cases (`len ≤ 1`, `len = 2`, fallback, bitmap). Its bitmap part is stated with `Nat`
words (`w.toNat`) and `Nat.log2`: Kraken's `bsr` is `63 − clz a` for `a ≠ 0`, which is
`Nat.log2 a.toNat`; with `b` the top bit, `word ^ (1 << b) = word − 2^b`; in the set loop the
test is `Nat.testBit (B w) (off % 64)`, and after a clear test `B w ||| 2^j = B w + 2^j`.

## 4. Why the result is `sortCells` of the segment

Write `xs` for the segment `X[start, start + len)` as a list and `S` for its set of values.

1. **k ≤ 1**: `sortCells` of a list of length ≤ 1 is itself (`Sortints.post_small`).
2. **k = 2**: `sortCells [a, b] = if a ≤ b then [a, b] else [b, a]` (`sortCells_eq_fast`,
   case 2 of `sortCellsFast`). The asm's `a > b` is the unsigned compare of the zero-extended
   values, which is the `Nat` order.
3. **Fallback**: the old routine's post, verbatim.
4. **Bitmap** (k ≥ 3, window ≤ 64 words, no repeat):
   - after `.Lsi_mm`: `lo = min xs`, `hi = max xs`. So for every `v ∈ xs`,
     `base ≤ v` and `v − base ≤ hi − base < 64·W`, so `off < 64 W`, `w < W ≤ 64`.
   - after `.Lsi_z` and `.Lsi_s` (no repeat): `xs` is `Nodup`, and `B[j]` has bit `r` iff
     `base + 64 j + r ∈ S` (for `j < W`, `r < 64`). Since `base % 64 = 0`, `off & 63 = v % 64`.
   - the extraction writes `S` in decreasing order into `x[k−1], x[k−2], …`; it writes exactly
     `|S| = k` values, so `i` ends at 0 and never wraps (popcount of `B` = `k`).
   - so the final segment is `S` listed in strictly increasing order: `Pairwise (· < ·)` and a
     permutation of `xs` (`xs` is `Nodup`, both have the same elements and length `k`).
   - `sortCells xs` is a permutation of `xs` and `Pairwise (· ≤ ·)`. Two lists that are
     permutations of each other and both `≤`-sorted are equal (antisymmetry; the lemma
     `List.eq_of_perm_of_sorted`-style is proved by induction, it is not in core). So the
     segment is `sortCells xs`.
   - Outside the segment nothing is written; `Z.size = X.size`.

## 5. Register map

| phase | registers |
|---|---|
| entry / small | rdi x, esi k; k = 2: eax a, edx b |
| `.Lsi_mm` | rdi x, rsi k (as entry), r8 n = k, rax lo, rdx hi, rcx i, r9 v |
| window | rax base, rdx wm1, r10 W |
| `.Lsi_z` | rcx c, r10 W, rax base |
| `.Lsi_s` | r11 i, rcx off then `&B[w]`, rdx w, r9 bit; rax base, r8 n, r10 W; rsi, rdi as entry |
| `.Lsi_w` / `.Lsi_wn` | rdx d, r9 word, r11 i, rsi vb (rsi is first clobbered here) |
| `.Lsi_b` | rcx b, r10 value then `1 << b` (r10's W is dead after `movq %r10, %rdx`) |
| `.Lsi_old` | as at entry for rdi, rsi, rsp, rbx, rbp, r12-r15 |

## 6. Blocks and loops, with the invariant at each loop head

`n = k`, `xs = x[0 .. n)` at entry (unchanged until the extraction), `B` the 64 words at
`rsp − 512`, all other memory as at entry.

1. **E** (entry → `ret`, `.Lsi_big`): `k < 2` returns, `k = 2` compare-exchange and returns.
2. **M0** `.Lsi_big`: `r8 = n`, `rax = rdx = x[0]`, `rcx = 1` (`n ≥ 3`).
3. **`.Lsi_mm`**. Invariant: `1 ≤ i < n`, `lo = min x[0 .. i)`, `hi = max x[0 .. i)`.
   Exit at `i = n`.
4. **window** (→ `.Lsi_old` or `.Lsi_z`): `base = lo − lo % 64`, `W − 1 = (hi − base) / 64 ≤ 63`.
5. **`.Lsi_z`**. Invariant: `0 ≤ c < W`, `B[j] = 0` for `j < c`. Exit at `c = W`.
6. **`.Lsi_s`**. Invariant: `0 ≤ i < n`; `x[0 .. i)` is `Nodup`; for `j < W`, `r < 64`:
   `testBit B[j] r ↔ base + 64 j + r ∈ x[0 .. i)`; `B[j] = 0` for `W ≤ j` is not needed (words
   `≥ W` are never read). Exits: `.Lsi_old` on a set bit (then `x[i] ∈ x[0 .. i)`, the
   state is the entry state up to scratch registers and stack); `i = n`.
7. **`.Lsi_w`**. Invariant: `1 ≤ d ≤ W`; with `T = {v ∈ S : v < base + 64 d}`:
   `i = |T|`; `x[i .. n)` = the elements of `S \ T` in increasing order; `x[0 .. i)` unchanged
   (still `xs[0 .. i)`, irrelevant); `B` unchanged.
8. **`.Lsi_b`**. Invariant: `word ≠ 0`, `word`'s bits ⊆ `B[d−1]`'s bits;
   with `T' = {v ∈ S : v < vb} ∪ {vb + r : testBit word r}`: `i = |T'|` and `x[i .. n)` =
   `S \ T'` in increasing order. Step: `b = log2 word` is the maximum of `T'` (everything below
   `vb` is `< vb + b`), so writing it at `x[i − 1]` keeps the order, and `word − 2^b` removes it.
9. **`.Lsi_wn`**: `--d`; exit at `d = 0` with `T = ∅`, `i = 0`, `x[0 .. n)` = `S` in order; `ret`.

Proof-shaping choices:
- All index, value and pointer arithmetic is 64-bit on zero-extended values; the only 32-bit
  ops are the loads/stores (`movl`), `cmpl $2, %esi`, `movl %esi, %r8d` and
  `movl $1, %r9d/%r10d`.
- The two `shlq %cl` are followed by `testq`/`xorq` (which set the flags themselves); no flag is
  read after a shift by `cl` or after `bsr` (whose other flags are undefined).
- No `bts/btc/btr` with a register; no bsf/tzcnt/lzcnt/BMI; only encodings of `Decode.lean`
  (decoder check: 0 disagreements).
- Every jcc stays inside the chunk; the only out-of-chunk branch is `jmp 0x408000`.
- rsp is constant: the bitmap is addressed `-512(%rsp,%rcx,8)` (zero loop) / `-520(%rsp,%rdx,8)`
  (word loop). The set loop computes the word's address first,
  `leaq -512(%rsp,%rdx,8), %rcx`, and then tests and ors through `(%rcx)`:
  `testq %r9,(%rcx); jne .Lsi_old; orq %r9,(%rcx)`. The kernel hits "deep recursion" on
  `orq %r9,-512(%rsp,%rdx,8)` (a SIB read-modify-write; SS4, `~/track3-scratch/ss4/probe*.lean`).

## 7. Measurements

Current ELF `350e707b834fd5317ad80a0fb6069954f04c8d4c9a373eda919dd8055f6aaa50`
(`~/track3-scratch/ss4/b2/sparse`, the set loop through `leaq` + `(%rcx)`; t3/ss). Dense unchanged
(`ef354d36…fb80`).

- Decoder check: 14198 instructions, 74 regions, 1251 labels, 0 disagreements.
- `outcheck.py --sparse`: 149/149. `randtest_sp.py` seed 1: 400/400 identical.
- Byte diff vs `c661b410`: nothing outside F.
- `counts.py … sparse 9adfdb0e 350e707b --rounds 3` (`~/track3-scratch/ss4/counts2.json`;
  base/candidate):

  | | total | paired geomean |
  |---|---|---|
  | cycles | **1.088** | **1.038** |
  | instructions | 1.040 | 1.016 |

The first candidate below (`c661b410`, set loop `testq/orq %r9, -512(%rsp,%rdx,8)`) is kept
for the record.

### 7a. The first candidate (`c661b410`)

ELF `c661b410353856f2ab58abb93c2b83ea66a3cdb8367c46f06ce31c4cb203d863`
(`~/track3-scratch/ss/b1/sparse`, commit 38795ca4 on `t3/ss`). Dense unchanged
(`ef354d36…fb80`).

- `check_decoder_to.sh`: 14197 instructions, 74 regions, 1251 labels, 0 disagreements.
- `outcheck.py --sparse`: 149/149.
- `randtest_sp.py 9adfdb0e c661b410 rt1 1 400`: 400/400 identical.
- A native unit test of the routine (`~/track3-scratch/ss/ut`: the asm with the fallback jump
  renamed to a `qsort` wrapper, 2M random calls with k up to 2000, windows up to 6000, values
  up to 2^31 − 1, 20% with repeats): all equal to `qsort`, 425k of them through the fallback.
- `counts.py … sparse 9adfdb0e c661b410 --rounds 3` (`ss/counts1.json`; base/candidate):

  | | total | paired geomean |
  |---|---|---|
  | cycles | **1.089** | **1.038** |
  | instructions | 1.040 | 1.017 |

  The bar (1.02 cycles over iteration 1) is cleared. A few instances with small hit sets over
  a wide window (bliss-ag) run about 1% more instructions (the zero loop), but fewer cycles.
- Differences from SR's transplant: no `sub/add rsp` (bitmap addressed below rsp), the set
  loop tests and ors memory directly (rsi stays the entry `k`, so the fallback needs no
  restore), unsigned 64-bit compares, and the extraction goes from the top bit down with
  `bsr` and `xor (1 << b)` (8 instructions per element instead of 12, and `Nat.log2` instead
  of `x & -x` in the proof).
