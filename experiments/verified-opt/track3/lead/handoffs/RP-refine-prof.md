# RP: t3_refine profile and refine variants (measure only) -- handoff

Status: FINAL (measurement and prototypes only; no Lean). Worktree `~/track3-scratch/wt-rp`,
branch `t3/rp` (not pushed); scratch `~/track3-scratch/rp`.

## 1. Profile of t3_refine (fabe1075)

The baseline is `~/track3-scratch/rp/build-base/dense`, built from t3/rp at 163a52da. Its sha256
fabe1075b92d15c8ba8b284a5ca428896e4f6292ab66c54927bb8c994d5141d9 is byte-identical to
`W/.lake/verified-opt/track3/frames/fabe1075/dense`.

Method: `perf record -e cycles:u` over 6 runs of the 149 inputs (`rp/runall6.sh`), 97439
samples. t3_refine has 59115 of them (60.7% of all user samples, the shell loop included).
`rp/bylabel.py` aggregates the samples by label, with label offsets taken from `as -L` of t3.s.
Raw per-label table: `rp/prof-base.txt`.

`perf stat` over one pass of the corpus: 24.0 G cycles, 72.8 G instructions, IPC 3.03,
branch-miss rate 0.37%. So the routine is limited by instruction count and by memory-latency
chains, not by mispredictions. The two latency chains that matter:
- store-to-load forwarding in the partition's out path (`lab[c1]` is stored and then reloaded
  at the next test);
- the `incl bucket[cnt]` read-modify-write chain in the count loop.

| Region (A1 labels) | samples | % of t3_refine |
|---|---|---|
| I init: cell list + ptn scan (`.Linit*`, scan 3.4%) | 2455 | 4.2% |
| M main head + split2 scan (`.Lmain`..`.Lsplit2_done`) | 361 | 0.6% |
| T cell walk (`.Lt_cell`, `.Lt_scanned`, `.Lt_single`, `.Lt_split`, `.Lt_next`) | 2299 | 3.9% |
| T ptn scan `.Lt_scan` | 4559 | 7.7% |
| **T partition `.Lt_part` (27.6%) + `.Lt_out` (5.8%)** | 19739 | **33.4%** |
| T split bookkeeping (`.Lt_parted`..`.Lt_link`) | 445 | 0.8% |
| W workset build (`.Lnt`..`.Lnt_go`) | 327 | 0.6% |
| N cell walk (`.Ln_cell`, `.Ln_scanned`, `.Ln_split`) | 1151 | 1.9% |
| N ptn scan `.Ln_scan` | 2041 | 3.5% |
| N count: `.Ln_elem` (row offset, mode test, pair bit tests) | 5294 | 9.0% |
| N count: popcount window `.Ln_window`/`.Ln_word` | 5710 | 9.7% |
| N count: `.Ln_counted` (first-element test) | 2092 | 3.5% |
| N count: `.Ln_bmin`/`.Ln_bmax`/`.Ln_bump`/`.Ln_enext` (`.Ln_bump` 10.0%) | 8070 | 13.7% |
| N groups/place/copy/active (`.Ln_groups`..`.Ln_copied`; place 2.1%) | 1826 | 3.1% |
| N sub-cell relink incl. ptn scan (`.Ln_tail`..`.Ln_done`; subscan 2.0%) | 2743 | 4.6% |
| F finish | 3 | 0.0% |

Hottest instructions (`perf annotate`):
- `je` after `testq %rbx,(%rdi,%rax,8)` in `.Lt_part`: 15%.
- `mov %eax,(%r14,%r8,4)` right after `incl (%rdi,%rax,4)` in `.Ln_bump`: 10%. This is the
  latency of the bucket read-modify-write chain.
- `mov %rcx,%rax` after the `lab[c1]` load in `.Lt_part`: 9.7%.
- `jle` of `.Lt_scan`: 6.6%.

Other routines: t3_isautom 10.0%, t3_targetcell 9.8%, nextelement 0.39% (inlining it is not
worth doing), old refine 1.3%.

## 2. Variants

All counts are against fabe1075, from `counts.py` (`rp/counts-X.json`), in the form total ratio
/ paired geomean. All variants pass outcheck 149/149. All pass the decoder check with
0 disagreements, both whole and chunked (`rp/dc-X`, logs `rp/dc-X.log`).

The variants edit t3_refine in place, so t3_targetcell and t3_isautom move by 64 to 192 bytes.
The final routine would instead be appended as `t3_refine2`; the layout effect of that should be
small but was not measured.

| Variant | contents | instructions | cycles | cycles base -> cand (G) |
|---|---|---|---|---|
| ce2 | cellend only | 1.157 / 1.149 | 1.182 / 1.170 | 23.91 -> 20.23 |
| ends (on ce2) | track 2's ends path | quick `perf stat`: -0.06% instructions | -- | -- |
| P | partition only | 1.019 / 1.015 | 1.068 / 1.047 | 23.91 -> 22.38 |
| Q | pair-mode count loop only (`bucket[0..2]` all written) | 0.999 / 0.994 | 1.015 / 1.011 | 23.75 -> 23.41 |
| **T1** | P + every ptn scan bottom-tested | 1.047 / 1.040 | **1.153 / 1.129** | 23.87 -> 20.70 |
| T2 | T1 + Q with the C's exact bucket writes | 1.039 / 1.026 | 1.166 / 1.131 | 23.83 -> 20.44 |
| CP | cellend + P | 1.183 / 1.169 | 1.285 / 1.258 | 23.80 -> 18.52 |
| CT1 | CP + init scan bottom-tested (`S_BMIN`, frame 152) | 1.183 / 1.170 | 1.303 / 1.266 | 23.80 -> 18.26 |
| **CT3** | CT1 without `S_BMIN`: sub-cell ptn scan kept (bottom-tested), frame 136 | 1.180 / 1.165 | **1.299 / 1.261** | 23.81 -> 18.33 |
| CT2 | CT1 + pair mode (exact bucket writes) | 1.173 / 1.151 | 1.306 / 1.264 | 23.82 -> 18.23 |
| v3 | ce2 + P (bottom test only) + init scan + pair mode with pre-zeroed `bucket[0..2]` | 1.218 / 1.202 | 1.219 / 1.178 | 23.88 -> 19.59 |
| v5 | v3 + pair counts in registers + partition keeps `lab[c1]` | 1.184 / 1.164 | 1.317 / 1.269 | 23.85 -> 18.11 |
| v6 | v5 + pair `bmin`/`bmax` from registers | 1.182 / 1.162 | 1.329 / 1.282 | 23.86 -> 17.96 |

What each piece is:
- **cellend**: no new memory. Each nonsingleton cell's end is kept in `count[c+1]`. That slot is
  never a list slot, because c+1 lies inside the cell, and `count` is `Owned` scratch in
  RefineContract.
  - Singleton test: `ptn[c] <= level`, one load.
  - Writes:
    - init: `count[cell1+1] = cell2`;
    - trivial split: `count[cell1+1] = c2` if `c2 > cell1`, and `count[c1+1] = cell2` if
      `c1 < cell2`;
    - nontrivial pass: when `bmin == bmax`, `count[cell1+1] = cell2` is restored (the count loop
      overwrote it) and the relink loop is skipped; otherwise the relink writes
      `count[c1+1] = c2` for every nonsingleton sub-cell.
  - The head reads: `.Lt_cell`, `.Ln_cell` and `.Lsplit2` read `cell2 = count[c+1]`.
  - ce2/CT1 relink the sub-cells from bucket (after the place loop, `bucket[k]` is the end+1 of
    group k, or 0 for an empty group). That needs bmin saved in a new frame slot `S_BMIN`
    (frame 152, stack 208). CT3 keeps the ptn sub-cell scan instead, so it needs no frame change.
  - bucket's upper half (track 2's posp) is **not** needed, and neither is growing bucket to
    2n+2: t3_refa's sizes and its allocation proof are unchanged.
- **ends**: worthless here, because the pair mode already takes every 2-member splitter.
- **P**: `.Lt_part` becomes bottom-tested (`cell1 < cell2` at entry). The out path keeps the new
  `lab[c1]`, loaded from `lab[c2]`, in rcx and jumps to `.Lt_test`, so the stored value is not
  reloaded. The memory writes are identical in value and order to fabe1075's.
- **bottom-tested scans**: `cmp; jle out; L: inc; cmp; jg L` in place of
  `L: cmp; jle out; inc; jmp L`, for `.Linit_scan`, `.Lt_scan`, `.Ln_scan` and `.Ln_subscan`.
  This alone (T1 vs P) gives about 8% of cycles.
- **pair mode (Q)**: the count loop is split by S_MODE into a pair loop and a window loop.
  - The pair loop has no first-element branch and no bmin/bmax tracking.
  - It accumulates S = sum of cnt and Q = sum of (a & b) in registers.
  - After the loop: `bucket[2] = Q`, `bucket[1] = S - 2Q`, `bucket[0] = size - S + Q`, and
    bmin/bmax are taken from these values.
  - T2/CT2 store only `bucket[bmin..bmax]`, so the bucket memory equals the C's.
  - It gains about 1 to 3%, around the noise level, on top of the others.

ELFs (sha256):
- ce2 `rp/build-ce2/dense` 97cd08fcb9d233eb418992fa2498642b9cafdc059cea82792237ef20559033c6
- ce-ends `rp/build-ce-ends/dense` 4e2f6de85f929329184b67907f9c401903744afef4fa76e329c1062ad69c5cf5
- P `rp/build-P/dense` 9ef281098e611a9597d689f763123cb533851eebf30b2066c8797e4cb59806c9
- Q `rp/build-Q/dense` 217d675975343dc71ec0f62fda35066463be9396bd24337f5205f76e85336220 (source only in `rp/src-Q`)
- T1 `rp/build-T1/dense` d0235c2bea3e455b973c2d5ca56153164d3938b0e3ab94be10a402efd74ec2ab
- T2 `rp/build-T2/dense` a81c7b3fe507ef5368a6d88d2f9d686407bf9f7f64874b08ed8a8d13d654c48b
- CP `rp/build-CP/dense` 128bb61fac61ce3b1d02c892b558c9eadf43a91397f87a0c418960e084aa6c2a
- CT1 `rp/build-CT1/dense` 4a17cc5ff27f219d46ce2b4e08382e2bfe00194716d92dcf209663511d5dd46e
- CT3 `rp/build-CT3/dense` 6fe933ea41c507063921e2a5cba7ae99c642f279796243b9e5312f1c99785c53
- CT2 `rp/build-CT2/dense` 4b0bee3d2517168f6905a5d7bc6914c3f9e4c5e3a322c8481426696b4dfde3b4
- v3 `rp/build-v3/dense` 3c191ae8a305285a61031e01d8062354504fca1646e0d0ec88096d23d609414e
- v5 `rp/build-v5/dense` 685d57a6ac0f02f88174ee299d501da1f691b19048f0b258227c09b94e2b6df8
- v6 `rp/build-v6/dense` 774bb69a6976c9c0368a1d41ade307762fa474068c57b5fd7730dd94686753d9

t3_refine sizes in bytes: base 1852, P 1858, T1 1875, ce2 1896, CP 1902, CT1 1907, v6 2024,
T2 2014, CT2 2046.

Commits on t3/rp, read from git:
- 4f653bcb cellend (ce2)
- c5d55e68 ends, reverted in 6038396f
- 4a25cf83 v3
- 6c46f0b0 v5
- 3aab8406 v6
- snapshots: 0a4d12b8 P, 0359ad91 T1, 987e1bc3 T2, d0e050c4 CT1, e3bb8b8d CT2, 0b4a9c2b CT3
  (HEAD)

Rebuilding HEAD^ (CT2) reproduces 4b0bee3d...

## 3. Proof impact (iteration 1's proof is `P/Track4/Fn/T3Refine/*`, 17.6k lines)

- **P** (no Model or pure change; the writes are the same):
  - TrivPart.lean (313 lines) only: the loop is re-shaped to bottom-tested with two back
    edges, and the invariant gains `rcx = lab[c1]` on the out edge.
  - TrivScan.lean references the `.Lt_part` entry, so it needs a trivial touch.
- **bottom-tested scans** (no Model change; `cellEnd_spec` reused): the scan sub-loops in
  - Init.lean (`.Linit_scan`),
  - TrivScan.lean (`.Lt_scan`),
  - NcCountHead.lean + NcSegs.lean (`.Ln_scan`),
  - NcRelink.lean (`.Ln_subscan`).
  The invariants are the same; only the loop shape and the address bookkeeping change.
- **T1** in total: 5 loop proofs in about 5 files, roughly 1.5k lines touched, mostly
  mechanical. No change to Model.lean, the pure layer (P2 `run_refine`), State.lean, the frame
  or Segs' statements (the K1 segment table stays), except that TrivPart's and the scans'
  internal lemma statements change shape.
- **cellend (CT3 form)**:
  - Model.lean changes:
    - `trivCells` and `ntCells` read `cell2` as `count[c+1]` when `ptn[c] > level`, instead of
      `cellEnd`;
    - the init, trivial link, nontrivial `bmin == bmax` tail and relink gain their
      `count[c+1]` writes;
    - the `bmin == bmax` relink loop is skipped.
  - Pure layer: a new invariant EndInv: for every list member c with `ptn[c] > level`,
    `count[c+1] = cellEnd ...`. It has to be threaded through P2's `inv_init`/`inv_step`,
    PureTrivA/B, PureNtA/B, PureLoop and PureInv. The count loop breaks EndInv locally for the
    current cell and the tail re-establishes it.
  - Asm segments:
    - Init (extra store);
    - TrivScan (head: one load, no loop);
    - TrivLink (two conditional stores);
    - NcCountHead/NcSegs (head);
    - NcLoopSplit/NcSplitEntry/NcLoopCell (the `bmin == bmax` tail now writes two words and
      skips the relink);
    - NcRelink (one extra store per sub-cell);
    - Split2 (the `count[split1+1]` read; optional: keep the scan there, it costs 0.1%, and
      Split2/NtWSplit2 stay untouched).
  - Frame and stack are unchanged in CT3 (136 / 192). CT1's bucket-walk relink adds `S_BMIN`,
    which shifts every frame and argument offset in State.lean and all the segments, and it
    rewrites NcRelink. That is not worth its 0.3% over CT3.
  - Estimate: about 8 asm segment files plus the Model and an invariant across about 6 pure
    files. This is the costliest piece, and it carries about 2/3 of the total gain.
- **pair mode (Q, exact-bucket form)**: NcCount, NcCountBlocks (587), NcCountHead, NcCountSplit
  and NcCountLib (about 1.4k lines), plus a pure lemma (the model's `members` in pair mode equals
  the S/Q arithmetic). The Model is unchanged. Gain is about 1 to 2%, so it is not worth it.
- **ends**: NtW* + NcCountWin + Model (a third mode). Gain about 0, so it is not worth it.
- **nextelement inline**: at most 0.4%, and it would replace the call contract with a bsr loop
  proof. Not worth it.

## 4. Recommendation

1. **T1 first** (`t3_refine2` = T1): cycles 1.153 total / 1.129 paired geomean, for asm-only
   proof edits (about 5 loops, no Model or pure change, no frame change).
2. **Then cellend in CT3 form** (CT3 = T1's partition and init scan + cellend): 1.299 / 1.261 in
   total, so about 1.13x more on top of T1. It needs the Model change and the EndInv pure
   invariant, but no new memory, no bucket growth and no frame change. If proof time allows only
   one Model-changing step, this is the one.
3. Skip pair mode, ends and nextelement inlining (each is at most about 1 to 2%).

What remains after CT3 (profile of v5, `rp/prof-v5.txt`), as % of t3_refine:
- partition `.Lt_test` + `.Lt_out`: 36%, about 10 instructions per element;
- pair count loop: 15%;
- popcount window loop: 13%;
- window `incl` chain: 6%;
- init scan: 4%.
