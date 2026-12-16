# Verified optimization: benchmark infrastructure and frame 0

The shared benchmark of [VERIFIED-OPTIMIZATION-PLAN.md](../../VERIFIED-OPTIMIZATION-PLAN.md) (§5–§6): one corpus, one whole-process runner, one cactus/animation renderer for all eight lanes, the track-4 ELFs, and frame 0.

## Results (frame 0, 2026-12-12, AMD EPYC 9R14, shared 192-core host)

| Variant | Entrant | Solved | Total of medians | Paired geomean speedup vs track 4 | Total-time ratio vs track 4 |
|---|---|---:|---:|---:|---:|
| dense | track 1, stock CompCert4Lean | 149/149 | 22.37 s | 0.625× | 0.652× |
| dense | track 4, gcc `--enable-generic` (proof pending) | 149/149 | 14.59 s | 1 | 1 |
| dense | HexGraphIso, native Lean | 148/149 (tree3072 timed out at 30 s) | 232.25 s | 0.057× | 0.057× |
| sparse | track 1, stock CompCert4Lean | 149/149 | 6.10 s | 0.517× | 0.477× |
| sparse | track 4 (proof pending) | 149/149 | 2.91 s | 1 | 1 |
| sparse | HexGraphIso, native Lean | 149/149 | 33.96 s | 0.059× | 0.086× |

Speedup = track-4 time / entrant time (<1: slower than track 4). Each run had 6 rounds, with the median per instance.
- **Dense run:** CPU 133, busy 0.0 before and 0.12 after; load average 66 before, 102 after.
- **Sparse run:** CPU 111, busy 0.15 before and 0.13 after.

Both runs and the exploration run below were concurrent, on different CPUs. Raw samples are in [runs/](runs). The frame-0 figures are [figures/dense/frame-0.png](figures/dense/frame-0.png) and [figures/sparse/frame-0.png](figures/sparse/frame-0.png); the animations are `figures/{dense,sparse}.{gif,mp4}`.

**Track-4 ELFs:**
- `dense`: SHA-256 `99bb6608b065dc49b72ea6d215199816618294cf50202bc008aed8b3edca1408`, 73,528 bytes.
- `sparse`: SHA-256 `867f7cd0d0fe08fe3f8322e8a93811d0bee94fec27d85ade2842ff2031e78875`, 90,880 bytes.

Both are static and use no libc.

**Stock CompCert ELFs (track 1):**
- dense `2f3e216e2c947ff4bc0636556fc7e0ed6dcc8d59e8873302746abd18f6f251cd`, the same hash as `experiments/optimization/guarded-stock`;
- sparse `9e445e8aad6e91d7d7712de1db5371e077ea2bd0be078730d0fc6124dea7a469`.

**HexGraphIso entrants:**
- `nvDenseBench` `d988c020480f28544d2b6cfa789a1eedbeba7ec9bde3cfa8a728b6653c07894e`;
- `nvSparseExpected` `fcb9ce7397f0d2cba4a32f21c4bfeedc3405d86cbbc57be2adcb764883fa0042`.

### Frame 1 (dense): track 1 window refine

The artifact is the CompCert4Lean ELF `3c2513c9c72d304e6e651b192ee14794a8e08558390dba74305a43d501a95f71` from opt/track1 @ 6a5a587. It was built by `guarded.py` only after the guard passed. I copied it from that worktree's `.lake/guard-window/`. Its asm.json, names.json, dense.s and dense hashes all match `experiments/optimization/guarded-window/run.json`.
- **Theorem:** `NautyVerified.Optimization.Candidate.Correct`, proved as `Candidate.accepted` by `WindowProof.lean` (sha256 `3b7fb5b3…a92`).
- **Audit:** "Full C proof passed for this compiler input"; `'candidateCertified' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- The full record is in [frames.json](frames.json) under frame 1, `guard.dense`.

**Run.** [runs/frame1-dense](runs/frame1-dense) used the same protocol: track 1 window, stock CompCert and track 4 interleaved, 6 rounds, every output matching the expected output.
- HexGraphIso's dense samples are reused from frame 0 (same binary, same corpus). Its ratios are paired with frame 0's track-4 samples.
- Sparse frame 1 is identical to frame 0.

**Results:**

| | Total of medians | vs track 4 (geomean, total) | vs stock CompCert (geomean, total) |
|---|---:|---:|---:|
| window | 20.30 s | 0.738×, 0.771× | **1.179×, 1.197×** |
| stock CompCert | 24.30 s | 0.626×, 0.644× | 1 |
| track 4 | 15.65 s | 1 | — |

- The window build beats track 4 on 39 of 149 instances.
- It is slower than stock on 3: tree3072, gnp896-seed1 and triang-27.

**Host load.** The host was heavily loaded during this run: load average 90 before and 147 after, and the pinned CPU went from 48% to 98% busy because of other jobs.
- Absolute times are about 5–7% above frame 0; track 4 ran at 0.948× its frame-0 speed.
- The within-run interleaved ratios are stable: stock vs track 4 was 0.626× here and 0.625× in frame 0.

### Frame 2 (dense): track 1 window2 refine

The artifact is the ELF `2e7b5a77211f7602f5378355ad148e0d2506c02e324a50e6e04c4673d0a231bd` from opt/track1 @ b0886c8. I copied it from `.lake/guard-window2/` and checked the hash.
- **Guard:** `c_guard.py ... --proof experiments/optimization/WindowProof.lean --build .lake/guard-window2`, with `WindowProof.lean` sha256 `0dad7fde…6207`.
- **Audit:** `'candidateCertified' depends on axioms: [propext, Classical.choice, Quot.sound]` and "Full C proof passed for this compiler input".
- **Theorem:** `NautyVerified.Optimization.Candidate.Correct`, proved as `Candidate.accepted`.

**Run.** [runs/frame2-dense](runs/frame2-dense) interleaves window2, the frame-1 window ELF, stock CompCert and track 4 for 8 rounds. Eight is the smallest multiple of four entrants that is at least six. Every output matched the expected output. HexGraphIso's samples are reused from frame 0.

**Results:**

| | Total of medians | vs track 4 (geomean, total) | vs stock CompCert (geomean, total) | vs frame-1 window (geomean, total) |
|---|---:|---:|---:|---:|
| window2 | 17.51 s | 0.821×, **1.026×** | 1.322×, 1.592× | **1.119×, 1.318×** |
| window (frame 1) | 23.07 s | 0.734×, 0.778× | 1.181×, 1.208× | 1 |
| stock CompCert | 27.87 s | 0.621×, 0.644× | 1 | — |
| track 4 | 17.96 s | 1 | — | — |

- window2 beats track 4 on 54 of 149 instances, and its total time is now below track 4's.
- It is more than 2% slower than the frame-1 window on 13 instances, mostly small or startup-dominated ones.

**Host load.** The host was extremely loaded: load average 120 before and 284 after. The quietest CPU, 29, was 6% busy at selection and 100% busy by the end.
- Absolute times are about 20% above frame 0.
- The paired within-run ratios are stable: window vs track 4 was 0.734× here and 0.738× in frame 1; stock vs track 4 was 0.621× here and 0.625× in frame 0.

### Frame 3 (dense and sparse): track 2 joins

The artifacts come from opt/track2 @ 3ec89bc and were built by `experiments/hybrid/check.sh` into `.lake/t2-check4`. I copied them from there; the hashes match `experiments/hybrid/SHA256SUMS`.
- **dense:** `6e80248e31644780b9b4ba82e2d2233f621cc6382b4ea50b1502da3bd80bbcbe`, theorem `NautyVerified.Hybrid.densenauty_track2`.
- **sparse:** `7f8596cde652cad2054f1d45df97fe77bceae6196952567a7d9e83ebd4380caf`, theorem `NautyVerified.Hybrid.Sparse.sparsenauty_track2`.

The audit is in `.lake/t2-check4.log`: both theorems depend only on [propext, Classical.choice, Quot.sound].

**Runs.** [runs/frame3-dense](runs/frame3-dense) and [runs/frame3-sparse](runs/frame3-sparse) interleave track 2, the current best track 1 and track 4 for 6 rounds. Every output matched the expected output. This is the first full-corpus check of the sparse hybrid.

| Variant | Entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 (geomean, total) |
|---|---|---:|---:|---:|
| dense | track 2 hybrid | 25.89 s | 0.619×, 0.639× | 0.755×, 0.630× (vs window2) |
| dense | track 1 window2 | 16.30 s | 0.821×, 1.016× | 1 |
| dense | track 4 | 16.55 s | 1 | — |
| sparse | track 2 hybrid | 7.43 s | 0.529×, 0.490× | 1.021×, 1.027× (vs stock) |
| sparse | track 1 stock CompCert | 7.64 s | 0.518×, 0.477× | 1 |
| sparse | track 4 | 3.64 s | 1 | — |

**Host load.** The host was heavily loaded.
- **dense:** CPU 173 was 22% busy before and 64% after.
- **sparse:** CPU 59 was 63% busy before and 66% after.
- **Load average:** 137–202.
- **Effect:** absolute times are 10–25% above frame 0. The within-run ratios are stable: window2 vs track 4 is again 0.821×, and stock sparse vs track 4 is 0.518× against 0.517× in frame 0.

### Frame 4 (dense): track 2 iteration 1, window2 + Kraken `nextelement`

The artifact is the ELF `6a2eeb7eb638edcd8394bec96786f949c80175bd0cde69cc4877d538c609decc` from opt/track2 @ 527de6c, built into `.lake/t2-check5`. I copied it and checked the hash.
- **Theorem:** `NautyVerified.Hybrid.densenauty_track2`.
- **Audit:** `.lake/t2-check5.log` shows only [propext, Classical.choice, Quot.sound]. The coordinator reports that `scripts/check_trust.sh --hybrid` passes.

**Run.** [runs/frame4-dense](runs/frame4-dense) interleaves it with track 1 window2 and track 4 for 6 rounds. Every output matched the expected output. Sparse frame 4 is identical to frame 3.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs window2 (geomean, total) |
|---|---:|---:|---:|
| track 2 hybrid (window2) | 17.08 s | 0.815×, 0.990× | 0.989×, 0.978× |
| track 1 window2 | 16.70 s | 0.824×, 1.012× | 1 |
| track 4 | 16.91 s | 1 | — |

**Host load.** CPU 84 was 29% busy before and 9% after. The load average was 181 before and 157 after.

### Frame 5 (dense): track 1 trivout3a

The artifact is the ELF `7ce9928041f6dba23e3412e78d74905091c565322c656d2b92ead118b5b74cc4` from opt/track1 @ 8a0a149. I copied it from `.lake/guard-trivout3a/` and checked the hash.
- **Guard:** `c_guard.py ... --proof experiments/optimization/WindowProof.lean --build .lake/guard-trivout3a`, with `WindowProof.lean` sha256 `b798d67e…fe6`.
- **Audit:** `'candidateCertified' depends on axioms: [propext, Classical.choice, Quot.sound]` and "Full C proof passed for this compiler input", from `.lake/guard-trivout3a.log` lines 68520–68522.

**Run.** [runs/frame5-dense](runs/frame5-dense) interleaves trivout3a, window2, the track-2 window2 hybrid and track 4 for 8 rounds. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs window2 (geomean, total) |
|---|---:|---:|---:|
| track 1 trivout3a | 13.93 s | 0.849×, **1.045×** | 1.031×, 1.026× |
| track 1 window2 | 14.29 s | 0.823×, 1.019× | 1 |
| track 2 hybrid (window2) | 14.60 s | 0.812×, 0.997× | 0.986×, 0.978× |
| track 4 | 14.56 s | 1 | — |

trivout3a against track 2 is 1.046× on geomean and 1.048× on total time.

**Host load.** Load was lighter than in frames 1–4. CPU 102 was 21% busy before and 11% after, and the load average went from 67 to 74. Track 4's total, 14.56 s, matches frame 0's 14.59 s.

### Frame 6 (sparse): track 1 hitlist

The artifact is the ELF `d190530d4540e80250787f264c7d6c7978a54408693e4f0e2df2149d4b5ea877` from opt/track1 @ 0bf273f (guard 420d36e). I copied it from `.lake/guard-hitlist/` and checked the hash.
- **Theorem:** `SparseCandidate.Correct`, proved by `SparseCandidate.accepted`.
- **Guard:** `c_guard.py --sparse --build .lake/guard-hitlist`.
- **Audit:** "Full C proof passed for this sparse compiler input" and `'candidateCertified' depends on axioms: [propext, Classical.choice, Quot.sound]`. The log is `/tmp/t1_guard.log`, lines 70381–70383; opt-track1 has no `.lake/guard-hitlist*.log`.

**Run.** [runs/frame6-sparse](runs/frame6-sparse) interleaves hitlist, stock CompCert, the track-2 sparse hybrid and track 4 for 8 rounds. Every output matched the expected output. Dense frame 6 is identical to frame 5.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs stock CompCert (geomean, total) |
|---|---:|---:|---:|
| track 1 hitlist | 5.63 s | 0.526×, 0.504× | **1.019×, 1.049×** |
| track 2 hybrid | 5.83 s | 0.519×, 0.487× | 1.005×, 1.013× |
| stock CompCert | 5.90 s | 0.517×, 0.481× | 1 |
| track 4 | 2.84 s | 1 | — |

- hitlist against track 2 is 1.014× on geomean and 1.035× on total time.
- hitlist is more than 2% faster than stock on 48 instances and more than 2% slower on 10.

**Host load.** This was a quiet run: CPU 147 was 3% busy before and 2% after, with a load average of 64–67.

### Frame 7 (dense): track 2 iteration 2, trivout3a + Kraken `nextelement`

The artifact is the ELF `7c664de736e4505ffdbd84468879a634b0a61ccc8959ed4aa8ccf5cf56a0751d` from opt/track2 @ 01d153e, built into `.lake/t2-check9`. I copied it and checked the hash.
- **Theorem:** `NautyVerified.Hybrid.densenauty_track2`.
- **Audit:** `.lake/t2-check9.log` lines 200017–200018 show only [propext, Classical.choice, Quot.sound].

**Run.** [runs/frame7-dense](runs/frame7-dense) interleaves it with track 1 trivout3a and track 4 for 6 rounds. Every output matched the expected output. Sparse frame 7 is identical to frame 6.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs trivout3a (geomean, total) |
|---|---:|---:|---:|
| track 2 hybrid (trivout3a) | 13.52 s | 0.830×, 1.032× | 0.982×, 0.993× |
| track 1 trivout3a | 13.44 s | 0.845×, 1.039× | 1 |
| track 4 | 13.96 s | 1 | — |

**Host load.** CPU 3 showed a transient burst in the before-sample (55% busy) and was 2% busy after. The load average was 65–76.

### Frame 8 (sparse): track 1 loopsout

The artifact is the ELF `d551c14cd6bb1afcaf36289f4c17e8ff7b050a2828554f85ea1b6b20d7422747` from opt/track1 @ 693319a, built into `.lake/guard-loopsout`. I copied it and checked the hash.
- **Theorem:** `NautyVerified.Optimization.SparseCandidate.Correct`, proved by `candidateCertified`.
- **Audit:** `.lake/guard-loopsout.log` lines 70450–70452 show only [propext, Classical.choice, Quot.sound], then "Full C proof passed for this sparse compiler input."

**Run.** [runs/frame8-sparse](runs/frame8-sparse) interleaves it with track 1 hitlist (frame 6), the sparse track 2 hybrid and track 4 for 8 rounds. Every output matched the expected output. Dense frame 8 is identical to frame 7.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs hitlist (geomean, total) |
|---|---:|---:|---:|
| track 1 loopsout | 5.30 s | 0.543×, 0.524× | 1.029×, 1.042× |
| track 1 hitlist | 5.53 s | 0.528×, 0.503× | 1 |
| track 2 hybrid | 5.73 s | 0.521×, 0.485× | — (0.960×, 0.925× vs loopsout) |
| track 4 | 2.78 s | 1 | — |

**Host load.** CPU 15 was 11% busy before and 1% after. The load average was 20–31.

### Frame 9 (dense): track 1 isautomw2

The artifact is the ELF `d82c749206d86480972101ec15455f4a801e8a9913319a9270d2e6e4c12f8f91` from opt/track1 @ b0362bd, built into `.lake/guard-isautomw2`. I copied it and checked the hash.
- **Theorem:** `NautyVerified.Optimization.Candidate.Correct`, proved by `candidateCertified`. The guard module `WindowProof.lean` at b0362bd is byte-identical to the one in frame 5.
- **Audit:** `.lake/guard-isautomw2.log` lines 68674–68676 show only [propext, Classical.choice, Quot.sound], then "Full C proof passed for this compiler input."

**Run.** [runs/frame9-dense](runs/frame9-dense) interleaves it with track 1 trivout3a (frame 5), the track 2 trivout3a hybrid (frame 7) and track 4 for 8 rounds. Every output matched the expected output. Sparse frame 9 is identical to frame 8.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs trivout3a (geomean, total) |
|---|---:|---:|---:|
| track 1 isautomw2 | 12.92 s | 0.867×, 1.079× | 1.022×, 1.035× |
| track 1 trivout3a | 13.37 s | 0.848×, 1.043× | 1 |
| track 2 hybrid (trivout3a) | 13.54 s | 0.831×, 1.030× | 0.980×, 0.988× (0.959×, 0.954× vs isautomw2) |
| track 4 | 13.94 s | 1 | — |

**Host load.** CPU 58 was idle before and after. The load average rose from 31 to 64 during the run.

### Frame 10 (sparse): track 1 bcout

The artifact is the ELF `c89b8fbed6480af5acfa78a22f81d402707e02d1eb970c5b9f04db78c71ed93d` from opt/track1 @ 076a3fb, built into `.lake/guard-bcout`. I copied it and checked the hash.
- **Theorem:** `NautyVerified.Optimization.SparseCandidate.Correct`, proved by `SparseCandidate.accepted` (`candidateCertified`).
- **Audit:** `.lake/guard-bcout.log` lines 70477–70479 show only [propext, Classical.choice, Quot.sound], then "Full C proof passed for this sparse compiler input."

**Run.** [runs/frame10-sparse](runs/frame10-sparse) interleaves it with track 1 loopsout (frame 8), the sparse track 2 hybrid and track 4 for 8 rounds. Every output matched the expected output. Dense frame 10 is identical to frame 9.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs loopsout (geomean, total) |
|---|---:|---:|---:|
| track 1 bcout | 5.16 s | 0.552×, 0.537× | 1.016×, 1.025× |
| track 1 loopsout | 5.29 s | 0.543×, 0.524× | 1 |
| track 2 hybrid | 5.72 s | 0.521×, 0.484× | — (0.943×, 0.902× vs bcout) |
| track 4 | 2.77 s | 1 | — |

**Host load.** CPU 90 was 1% busy before and after. The load average was 23–60.

### Frame 11 (dense): track 2 with the Kraken-proved `refine_cells`

The artifact is the ELF `ed3d1ecfaf02dfcbc98d15cd6a54a822f844372317b0767cac9659385eb218d4` from opt/track2 @ 690a183, built into `.lake/t2-check11/external`. It replaces refine's cell loop with the Kraken-proved assembly `refine_cells`, on top of the Kraken `nextelement`. I copied it and checked the hash, which matches `experiments/hybrid/SHA256SUMS`.
- **Theorem:** `NautyVerified.Hybrid.densenauty_track2`.
- **Audit:** `.lake/t2-check11.log` lines 205098–205099 show only [propext, Classical.choice, Quot.sound], and line 275892 shows that the trust check passed.

**Run.** [runs/frame11-dense](runs/frame11-dense) interleaves it with the frame-7 track 2 hybrid, track 1 isautomw2 (frame 9) and track 4 for 8 rounds. Every output matched the expected output. Sparse frame 11 is identical to frame 10.

This is the first proved entrant whose geomean is at least as fast as track 4's.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs isautomw2 (geomean, total) | vs frame-7 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 refine_cells | 11.35 s | 1.011×, 1.226× | 1.168×, 1.134× | 1.218×, 1.188× |
| track 1 isautomw2 | 12.87 s | 0.866×, 1.081× | 1 | — |
| track 2 frame 7 | 13.49 s | 0.830×, 1.031× | 0.959×, 0.955× | 1 |
| track 4 | 13.91 s | 1 | — | — |

**Host load.** CPU 9 was idle before and after. The load average was 21–31.

### Frame 12 (dense and sparse): track 1 with Constprop, CSE and Deadcode

These artifacts are track 1's proved builds with CompCert's Constprop, CSE and Deadcode passes inside the compile equation (opt/track1 @ 77b6fee). The C source is unchanged: isautomw2 for dense and bcout for sparse. I copied both ELFs and checked their hashes.
- **Dense ELF:** `3e1b9b249cead04a4718aff8d617bf701b3e2c11335c36a9f86492b3aaad4703`.
- **Sparse ELF:** `a44b9adb2d1601e0737724df2f955d38217c1f2a338bf88ca1b0fd160abc3448`.
- **Theorems:** `Candidate.Correct` (dense) and `SparseCandidate.Correct` (sparse), both proved by `candidateCertified`.
- **Audit:** `.lake/guard-trio-dense.log` lines 74075–74077 and `.lake/guard-trio-sparse.log` lines 73652–73654 show only [propext, Classical.choice, Quot.sound], then "Full C proof passed".

**Run.** Every output matched the expected output in both variants.
- [runs/frame12-dense](runs/frame12-dense) interleaves the dense build with isautomw2 (frame 9), the track 2 refine_cells hybrid (frame 11) and track 4 for 8 rounds.
- [runs/frame12-sparse](runs/frame12-sparse) interleaves the sparse build with bcout (frame 10), the sparse track 2 hybrid and track 4 for 8 rounds.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs isautomw2 (geomean, total) |
|---|---:|---:|---:|
| track 2 refine_cells | 11.87 s | 1.009×, 1.231× | 1.166×, 1.137× |
| track 1 trio | 13.04 s | 0.885×, 1.120× | 1.023×, 1.035× (0.877×, 0.910× vs track 2) |
| track 1 isautomw2 | 13.49 s | 0.865×, 1.083× | 1 |
| track 4 | 14.61 s | 1 | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs bcout (geomean, total) |
|---|---:|---:|---:|
| track 1 trio | 5.12 s | 0.572×, 0.561× | 1.034×, 1.043× (1.095×, 1.155× vs track 2) |
| track 1 bcout | 5.34 s | 0.553×, 0.538× | 1 |
| track 2 hybrid | 5.91 s | 0.522×, 0.486× | — |
| track 4 | 2.87 s | 1 | — |

**Host load.** The host was heavily loaded throughout.
- **Dense:** CPU 143 was 36% busy before and 3% after, and the load average was 74–145. Absolute times are about 5% above frame 11, but the paired ratios match (isautomw2 against track 4 is 0.865× here and 0.866× in frame 11).
- **Sparse:** the first run, kept as [runs/frame12-sparse-busy](runs/frame12-sparse-busy), was on a CPU that was 56–80% busy. I re-ran it on CPU 46, which was 3–4% busy. The paired ratios of the two sparse runs agree to within 0.003.

### Frame 13 (dense): track 1 clist

The artifact is the ELF `710bd7a156fa11c15c676c1f12888d9a807d922af7108b93cb1dd5d2dbb1776f` from opt/track1 @ a88f156, built into `.lake/guard-clist`. I copied it and checked the hash.
- **Theorem:** `NautyVerified.Optimization.Candidate.Correct`, proved by `candidateCertified`.
- **Audit:** `.lake/guard-clist.log` lines 71887–71889 show only [propext, Classical.choice, Quot.sound], then "Full C proof passed for this compiler input."

**Run.** [runs/frame13-dense](runs/frame13-dense) interleaves it with the frame-12 trio build, the frame-11 track 2 refine_cells hybrid and track 4 for 8 rounds. Every output matched the expected output. Sparse frame 13 is identical to frame 12.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs trio (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 clist | 11.59 s | 0.960×, 1.242× | 1.080×, 1.110× | 0.947×, 1.014× |
| track 2 refine_cells | 11.75 s | 1.014×, 1.225× | — | 1 |
| track 1 trio | 12.86 s | 0.889×, 1.119× | 1 | — |
| track 4 | 14.39 s | 1 | — | — |

**Host load.** Before starting, `ps` showed a few Lean builds using about 15 of the 192 CPUs. CPU 11 was 14% busy before and 4% after. The load average was 79–138.

### Frame 14 (dense and sparse): track 2 rebased onto track 1's trio build

These artifacts are from opt/track2 @ f940aa3, built into `.lake/t2-check14`. Track 2 now sits on track 1's trio configuration: isautomw2 (dense) or bcout (sparse) C, compiled with Constprop, CSE and Deadcode. On top of that it adds the Kraken `nextelement`, plus `refine_cells` on dense. I copied both ELFs, checked their hashes, and confirmed that both match `experiments/hybrid/SHA256SUMS`.
- **Dense hybrid:** `bc41424d49cd99ae4102e262e4fb1d1cd9eebadf4c9410b798cba592b09b60fb`.
- **Sparse hybrid:** `972a1ff5ada20a4acb62167732ba0d3158faf494cb1f397f514dd94569d73af6`.
- **Theorems:** `NautyVerified.Hybrid.densenauty_track2` and `NautyVerified.Hybrid.Sparse.sparsenauty_track2`.
- **Audit:** `.lake/t2-check14.log` lines 205241–205242 show only [propext, Classical.choice, Quot.sound], and line 276176 shows that the trust check passed.

**Run.** Every output matched the expected output in both variants.
- [runs/frame14-dense](runs/frame14-dense) interleaves the dense hybrid with the frame-11 hybrid, track 1 clist (frame 13) and track 4 for 8 rounds.
- [runs/frame14-sparse](runs/frame14-sparse) interleaves the sparse hybrid with the frame-3 sparse hybrid, track 1 trio (frame 12) and track 4 for 8 rounds.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs clist (geomean, total) | vs frame-11 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 on trio | 12.41 s | 1.027×, 1.261× | 1.072×, 1.012× | 1.018×, 1.028× |
| track 1 clist | 12.56 s | 0.958×, 1.247× | 1 | — |
| track 2 frame 11 | 12.76 s | 1.009×, 1.227× | — | 1 |
| track 4 | 15.65 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs trio (geomean, total) | vs frame-3 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 on trio | 5.22 s | 0.575×, 0.560× | 0.999×, 0.993× | 1.092×, 1.144× |
| track 1 trio | 5.18 s | 0.576×, 0.564× | 1 | — |
| track 2 frame 3 | 5.97 s | 0.526×, 0.489× | — | 1 |
| track 4 | 2.92 s | 1 | — | — |

On sparse, the Kraken `nextelement` no longer buys anything over the trio build.

**Host load.** Before starting, `ps` showed a few Lean builds using about 10 of the 192 CPUs, and the load average was 73–120 throughout.
- **Dense:** CPU 28 was 4% busy before and 41% after. Absolute times are about 9% above frame 13, but the paired ratios held (clist against track 4 is 0.958× here and 0.960× in frame 13).
- **Sparse:** CPU 104 was 6% busy before and 14% after.

### Frame 15 (dense and sparse): trusted I/O: io_fast

**The trusted I/O changed at this frame, so earlier and later frames are not comparable on the I/O part.**

From this frame on, the track 1 builds link a buffered trusted `c/harness/io_stdio.c` (opt/track1 @ 2ff48d2, sha256 `999eefbe…`). Frames 0–14 linked the unbuffered file (`ba21fca3…`). The user chose this interim change of trusted provider under decision 6.
- **What is unchanged:** the end-to-end theorems are about the trace of `nv_read`/`nv_write` calls, and `io_stdio.c` sits outside them. The verified assembly is also unchanged. The dense `dense.s` and `asm.json` are byte-identical to frame 13's clist guard, and the sparse `sparse.s` and `asm.json` to frame 12's trio guard.
- **Other entrants:** the frame-14 track 2 hybrids measured here still link the old I/O. Track 4's freestanding layer has always had buffered I/O.

The two artifacts are below. I copied both and checked their hashes.
- **Dense (clist + io_fast):** `b664fcbcdec3e48e276dc3491092ea61a640f3eb370aea356f6d02ea4e85fd15`.
- **Sparse (trio + io_fast):** `c839b9d26b0a4e9f9e24b0926b71a6b68aee39a55e0c7a20dc8e754abd8b1775`.
- **Theorems:** `Candidate.Correct` and `SparseCandidate.Correct`, both proved by `candidateCertified`.
- **Audit:** `.lake/guard-io-dense.log` lines 71887–71889 and `.lake/guard-io-sparse.log` lines 73894–73896 show only [propext, Classical.choice, Quot.sound], then "Full C proof passed".

**Run.** Each run interleaves the io_fast build with the same assembly on the old I/O, the frame-14 track 2 hybrid (old I/O) and track 4, for 8 rounds: [runs/frame15-dense](runs/frame15-dense) and [runs/frame15-sparse](runs/frame15-sparse). Every output matched the expected output. Because the assembly is identical, the "vs same assembly, old I/O" column measures the I/O change alone.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs same assembly, old I/O (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 clist + io_fast | 10.51 s | 1.109×, 1.370× | 1.163×, 1.099× | 1.092×, 1.086× |
| track 2 frame 14 (old I/O) | 11.41 s | 1.016×, 1.262× | — | 1 |
| track 1 clist (old I/O) | 11.56 s | 0.954×, 1.246× | 1 | — |
| track 4 | 14.41 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs same assembly, old I/O (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 trio + io_fast | 3.82 s | 0.737×, 0.782× | 1.283×, 1.389× | 1.291×, 1.404× |
| track 1 trio (old I/O) | 5.31 s | 0.575×, 0.563× | 1 | — |
| track 2 frame 14 (old I/O) | 5.36 s | 0.571×, 0.557× | — | 1 |
| track 4 | 2.99 s | 1 | — | — |

**Host load.** Before starting, `ps` showed a few Lean builds using about 13 of the 192 CPUs. Dense ran on CPU 172 (8% busy before, 1% after) and sparse on CPU 113 (0.5% before, 11% after). The load average was 78–103. The paired ratios match the earlier frames: clist against track 4 is 0.954× here and 0.960× in frame 13, and trio against track 4 is 0.575× here and 0.576× in frame 14.

### Frame 16 (dense and sparse): track 1 zalloc 8-byte zero fill — dense regression kept

These builds come from opt/track1 @ d6e28e9. `c/harness/zalloc.c` now zero-fills 8 bytes at a time and is proved under the existing `zallocSpec`. The change sits on top of the frame-15 builds: clist + io_fast for dense, and trio + io_fast for sparse.
- **Scope of the change:** `git diff 2ff48d2 d6e28e9 -- c/` touches only `zalloc.c` and `csyntax/zalloc.json`, so the trusted I/O is still io_fast.
- **Dense ELF:** `84e31886ac514d35745eb53d0f3bc140912f355a9bff0dcc463026946067d799`.
- **Sparse ELF:** `2b37928867a47c3696d0def85e04cb8c2b46939ee81ba2e8b4111fe4ff119df4`.
- **Audit:** `.lake/guard-zf-dense.log` lines 68731–68733 and `.lake/guard-zf-sparse.log` lines 70628–70630 show only [propext, Classical.choice, Quot.sound], then "Full C proof passed".

**Dense is a regression, and it is kept.** The zero-fill build is 0.977× (geomean) and 0.981× (total) against frame 15. That matches track 1's own cycle measurement of 0.978×, which they attribute to a code-layout shift in refine. Sparse gains 1.032× (track 1 measured 1.033× in cycles).

**Run.** Each run interleaves the zero-fill build with the frame-15 build, the frame-14 track 2 hybrid (old I/O) and track 4, for 8 rounds: [runs/frame16-dense](runs/frame16-dense) and [runs/frame16-sparse](runs/frame16-sparse). Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs frame 15 (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 clist + io_fast (frame 15) | 10.32 s | 1.113×, 1.357× | 1 | — |
| track 1 + zero fill | 10.52 s | 1.088×, 1.332× | **0.977×, 0.981×** | 1.068×, 1.061× |
| track 2 frame 14 (old I/O) | 11.15 s | 1.018×, 1.255× | — | 1 |
| track 4 | 14.00 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs frame 15 (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 + zero fill | 3.41 s | 0.768×, 0.809× | 1.032×, 1.031× | 1.353×, 1.464× |
| track 1 trio + io_fast (frame 15) | 3.51 s | 0.744×, 0.785× | 1 | — |
| track 2 frame 14 (old I/O) | 4.99 s | 0.568×, 0.553× | — | 1 |
| track 4 | 2.76 s | 1 | — | — |

**Host.** The host rebooted before this frame, and the kernel changed from 6.12.116 to 6.12.120. None of this frame's state lived in /tmp.
- **Load:** before starting, the load average was 30 and no process used more than about 1.2 cores. Dense ran on CPU 17 (2% busy before and after) and sparse on CPU 66 (0% before, 5% after). The load average was 30–61.
- **Absolute times are lower than in frame 15:** track 4 took 14.00 s dense (frame 15: 14.41 s) and 2.76 s sparse (frame 15: 2.99 s). The paired ratios held: clist + io_fast against track 4 is 1.113× here and 1.109× in frame 15, and trio + io_fast is 0.744× here and 0.737× in frame 15.

### Frame 17 (dense): track 2 on clist + io_fast, with Kraken `refine_cells`

The artifact is the ELF `f321619d19c853cd5f1712281eb22906f0256919cf7a9ec5fa574cbf790d5d7d` from opt/track2 @ 1b6ea6b, built into `.lake/t2-check15/external`. It is track 1's clist with the buffered trusted I/O, and clist's whole nontrivial pass replaced by Kraken-proved `refine_cells` assembly, plus the Kraken `nextelement` leaf. I copied it and checked the hash, which matches `experiments/hybrid/SHA256SUMS`.
- **I/O and allocator:** it links io_fast (`io_stdio.c` is identical to opt/track1 2ff48d2). It does **not** include track 1's frame-16 zalloc 8-byte zero fill (`zalloc.c` is identical to 2ff48d2).
- **Theorem:** `NautyVerified.Hybrid.densenauty_track2`.
- **Audit:** `.lake/t2-check15.log` lines 205813–205814 show only [propext, Classical.choice, Quot.sound], and line 276976 shows that the trust check passed.

**Run.** [runs/frame17-dense](runs/frame17-dense) interleaves it with track 1 frame 16 (zero fill), frame 15 (clist + io_fast) and track 4 for 8 rounds. Every output matched the expected output. Sparse frame 17 is identical to frame 16: the check15 sparse hybrid only re-links, so I skipped it.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 frame 16 (geomean, total) | vs frame 15 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 clist + io_fast + refine_cells | 8.75 s | 1.341×, 1.614× | 1.232×, 1.211× | 1.204×, 1.188× |
| track 1 frame 15 (clist + io_fast) | 10.40 s | 1.114×, 1.359× | — | 1 |
| track 1 frame 16 (+ zero fill) | 10.60 s | 1.088×, 1.333× | 1 | 0.977×, 0.981× |
| track 4 | 14.13 s | 1 | — | — |

**Host load.** Before starting, `ps` showed a few Lean builds using about 12 of the 192 CPUs. CPU 30 was 0.5% busy before and 19% after. The load average was 75–105. The frame-16 regression reproduces exactly: 0.977× and 0.981×, the same as frame 16's own run.

### Frame 18 (dense and sparse): verified I/O

**The trusted base shrank at this frame** (decision 6, phase 2).
- **What moved:** track 1's `nv_read`/`nv_write` parsing and formatting (`c/harness/nv_io.c`) are now CompCert-compiled and proved.
- **What is still trusted:** only the byte shim `nv_getc`/`nv_putc`/`nv_fail` over read(2)/write(2), in `c/harness/io_stdio.c` (declared in `nv_sys.h`).
- **The statement:** it is now byte-level. The program terminates with `writes t = render (expected G)` (`NautyVerified/Statement/Final.lean` @ 7028b25).

The builds are from opt/track1 @ 7028b25, on top of frame 16 (the zero fill is kept). I copied both ELFs and checked their hashes.
- **Dense:** `9b40f85bcf6f73fa531280947d3be6c4b5dd243cc170a7aeac1128d795eef781`.
- **Sparse:** `fb8a15b560c87b653c1a4076860e7a7d4e33646f7fc4218434be661a0d145288`.
- **Audit:** `.lake/guard-io2-dense.log` lines 68796–68798 and `.lake/guard-io2-sparse.log` lines 70693–70695 show only [propext, Classical.choice, Quot.sound], then "Full C proof passed".

The track 2 entrants here still use trusted I/O: the frame-17 dense hybrid uses io_fast, and the frame-14 sparse hybrid uses the old unbuffered I/O.

**Run.** Each run interleaves the verified-I/O build with frame 16, track 2 and track 4 for 8 rounds: [runs/frame18-dense](runs/frame18-dense) and [runs/frame18-sparse](runs/frame18-sparse). Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs frame 16 (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 frame 17 (trusted io_fast) | 8.68 s | 1.341×, 1.608× | — | 1 |
| track 1 verified I/O | 10.29 s | 1.114×, 1.357× | 1.022×, 1.020× | 0.831×, 0.844× |
| track 1 frame 16 (trusted io_fast) | 10.49 s | 1.089×, 1.331× | 1 | — |
| track 4 | 13.96 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs frame 16 (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 frame 16 (trusted io_fast) | 3.69 s | 0.767×, 0.813× | 1 | — |
| track 1 verified I/O | 3.70 s | 0.759×, 0.812× | **0.989×, 0.998×** | 1.328×, 1.455× |
| track 2 frame 14 (old I/O) | 5.38 s | 0.571×, 0.558× | — | 1 |
| track 4 | 3.00 s | 1 | — | — |

On sparse, the verified I/O costs about 1% by geomean. That is recorded as a regression and kept.

**Host load.** Before starting, `ps` showed a few Lean builds using about 8 of the 192 CPUs. Dense ran on CPU 71 (1.5% busy before, 19.5% after) and sparse on CPU 102 (7% before, 13% after). The load average was 73–111. The paired ratios held: the frame-16 builds against track 4 are 1.089× dense and 0.767× sparse, against 1.088× and 0.768× in frame 16.

### Frame 19 (dense and sparse): track 1 64-byte function alignment + sgloops

**From this frame on, function alignment removes the code-layout noise.**
- **How:** track 1's `scripts/align_functions.py` rewrites each function's `.align 16` to `.align 64` in the printed assembly (76 functions).
- **Why it is proof-neutral:** the padding sits between functions and is never executed, and the proved `asm.json` is unchanged. The aligned-only builds have `asm.json` byte-identical to frame 18. The rewrite is part of the trusted printing/assembly step.
- **What it fixes:** functions keep their cache-line offset when other code changes size. That removes the layout swings seen in frames 16 and 18, so later deltas measure code changes rather than layout.

The builds are from opt/track1 @ f4947aa, and both guards for each variant passed.
- **sgloops:** counted loops become do-whiles, with locally copied marks, in the sparse search helpers (`isautom_sg`, `cheapautom`, `trivhits`, `bestcell_sg_count`). Dense shares only the `cheapautom` change.
- **Aligned-only baselines:** the frame-18 program with alignment only. They are drawn as extra light-blue curves, so the frame separates alignment from sgloops.

| Build | sha256 | Guard log (opt-track1) |
|---|---|---|
| dense, aligned + sgloops | `9818a68368e42b5f6a6c047bfb1718ec172b9c6423ad2a52daa69143f1532eb9` | `.lake/guard-sl-dense.log` 68804–68807 |
| dense, aligned only | `adfda4391aad88bf181feae06d18be3fc15239f582f57432c1b3ff0044122977` | `.lake/guard-al-dense.log` 68796–68799 |
| sparse, aligned + sgloops | `1d872730f7e4a210e160caf76e6713e4424f84acf28a4ac891bbd8795ce18f00` | `.lake/guard-sl-sparse.log` 70679–70682 |
| sparse, aligned only | `f4066aae4781dbb16956c9eea119948ca3ec5e51bf553217005be71d803a4ae4` | `.lake/guard-al-sparse.log` 70693–70696 |

All four logs show only [propext, Classical.choice, Quot.sound], then "Full C proof passed" and "aligned 76 functions to 64 bytes".

**Run.** Each run has 5 entrants and 10 rounds: [runs/frame19-dense](runs/frame19-dense) and [runs/frame19-sparse](runs/frame19-sparse). Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs aligned only (geomean, total) | vs frame 18 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 frame 17 (trusted io_fast) | 8.67 s | 1.342×, 1.610× | — | — |
| track 1 frame 18 (unaligned) | 10.28 s | 1.113×, 1.359× | — | 1 |
| track 1 aligned + sgloops | 10.38 s | 1.100×, 1.346× | 1.001×, 1.002× | **0.989×, 0.990×** |
| track 1 aligned only | 10.40 s | 1.100×, 1.343× | 1 | 0.988×, 0.988× |
| track 4 | 13.96 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs aligned only (geomean, total) | vs frame 18 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 aligned + sgloops | 3.43 s | 0.764×, 0.833× | 1.006×, 1.028× | 1.015×, 1.032× |
| track 1 aligned only | 3.53 s | 0.760×, 0.810× | 1 | 1.009×, 1.004× |
| track 1 frame 18 (unaligned) | 3.54 s | 0.753×, 0.806× | — | 1 |
| track 2 frame 14 (old I/O) | 5.16 s | 0.567×, 0.554× | — | — |
| track 4 | 2.86 s | 1 | — | — |

**Dense is a regression, and it is kept.** Alignment alone costs 1.2%, because frame 18's unaligned layout happened to be favourable. The `cheapautom` change is neutral.

On sparse, alignment and sgloops each add about 1% by geomean, and sgloops adds 2.8% on total time.

**Host load.** Before starting, `ps` showed a few Lean builds and a mutation checker, using about 8 of the 192 CPUs. Dense ran on CPU 37 (17% busy before, 7% after) and sparse on CPU 59 (6% before, 2.5% after). The load average was 64–83. The paired ratios held: frame 18 against track 4 is 1.113× dense and 0.753× sparse, against 1.114× and 0.759× in frame 18.

### Frame 20 (dense and sparse): track 1 clpair (dense) and sgscan (sparse)

**The theorem widened at this frame.** Since opt/track1 52f342c (decision 8, option c), track 1's end-to-end theorem covers any input in the `scanf("%ld")` token grammar. The ELFs are unchanged by that.

The builds are from opt/track1 @ 52f342c, with 64-byte function alignment as in frame 19. I copied both ELFs and checked their hashes.
- **Dense, `clpair`** (refine counts a two-position splitter by two bit tests): `4e95f648140fa76bf44cff4a9fd2b04b1f9b193e5c12a0b2e6e82a061df9be9f`.
- **Sparse, `sgscan`** (`refine_sg` orders the touched cells by a mark scan instead of sorting): `63b70ffdb371b4c902e9e5e37902a09ede6e50a93e1803262f6dad06d1775332`.
- **Audit:** the logs show only [propext, Classical.choice, Quot.sound], then "Full C proof passed" and the alignment line.
  - Sparse: `.lake/guard-sv-sparse.log` lines 70679–70683.
  - Dense: the original `.lake/guard-sv-dense.log` was overwritten by a later re-run that failed (exit 2, "--build requires a new output directory"). I cite `.lake/guard-d8-dense.log` lines 68879–68883 instead, whose build is byte-identical: same `dense`, `dense.s` and `asm.json`.

**Run.** Each run interleaves the new build with frame 19 (aligned + sgloops), track 2 and track 4 for 8 rounds: [runs/frame20-dense](runs/frame20-dense) and [runs/frame20-sparse](runs/frame20-sparse). Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs frame 19 (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 frame 17 (trusted io_fast) | 9.27 s | 1.342×, 1.615× | — | 1 |
| track 1 clpair | 10.40 s | 1.178×, 1.440× | 1.070×, 1.070× | 0.878×, 0.892× |
| track 1 frame 19 | 11.13 s | 1.101×, 1.346× | 1 | — |
| track 4 | 14.97 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs frame 19 (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 sgscan | 3.42 s | 0.777×, 0.873× | 1.014×, 1.042× | 1.366×, 1.563× |
| track 1 frame 19 | 3.56 s | 0.766×, 0.838× | 1 | — |
| track 2 frame 14 (old I/O) | 5.35 s | 0.569×, 0.558× | — | 1 |
| track 4 | 2.99 s | 1 | — | — |

**Host load.** The host was busy, with a load average of 86–138.
- **Restart:** the first dense start picked CPU 190 at 33% busy. I stopped it before any samples were kept, waited until the quietest CPU was under 5% busy, and restarted.
- **During the runs:** dense CPU 127 was 4.5% busy before and 59% after. Sparse CPU 69 went from 15% to 43%, and the host mean from 46% to 80%.
- **Effect:** absolute times are up (track 4 took 14.97 s dense against 13.96 s in frame 19). The paired ratios held: frame 19 against track 4 is 1.101× dense and 0.766× sparse, against 1.100× and 0.764× in frame 19.

### Frame 21 (dense and sparse): track 2 on verified I/O, with a Kraken `refine_sg` core on sparse

Both hybrids are rebased onto track 1's verified I/O, from opt/track2 @ 5e13bd2 (built into `.lake/t2-check18`). Both theorems take no hypotheses.
- **C base:** opt/track1 e3bbf25. Its `io_stdio.c` byte shim, `nv_io.c` and `zalloc.c` are identical to track 1's at e3bbf25.
- **Track 2 is not on track 1's latest C.** e3bbf25 predates track 1's clpair/sgscan (52f342c, frame 20).
- **Sparse:** it also replaces `refine_sg`'s core with Kraken-proved assembly (`sg.o`).
- **ELFs:** dense `b1ad7d337b63ca2483317c462fb4fb44ff5c0ce5a879123228519bd659f51956`, sparse `8a53b5f21f27599c1ed427db70dcbf2cc787333c173e6d48f892365dbd52f1f1`. I copied both and checked their hashes, which match `experiments/hybrid/SHA256SUMS`.
- **Audit:** `.lake/t2-check18.log` lines 226319–226320 show only [propext, Classical.choice, Quot.sound] for both theorems, and line 299349 shows that the trust check passed.
- **Caveat:** the last sparse closure commit, 44ead85, is Lean-only and came after check18. It changes only `SHA256SUMS` and `SparseTrack2.lean`. The ELFs are unchanged, and the coordinator re-audited `sparsenauty_track2` after it.

**Run.** Each run interleaves the new hybrid with track 1 frame 20, the previous track 2 hybrid and track 4 for 8 rounds: [runs/frame21-dense](runs/frame21-dense) and [runs/frame21-sparse](runs/frame21-sparse). Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 clpair (geomean, total) | vs frame-17 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 frame 17 (trusted io_fast) | 9.01 s | 1.340×, 1.607× | — | 1 |
| track 2 verified I/O | 9.05 s | 1.340×, 1.600× | 1.141×, 1.115× | 1.000×, 0.996× |
| track 1 clpair (frame 20) | 10.09 s | 1.175×, 1.435× | 1 | — |
| track 4 | 14.47 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 sgscan (geomean, total) | vs frame-14 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 verified I/O + Kraken refine_sg | 3.08 s | 0.828×, 0.913× | 1.061×, 1.047× | 1.453×, 1.643× |
| track 1 sgscan (frame 20) | 3.22 s | 0.780×, 0.872× | 1 | — |
| track 2 frame 14 (old I/O) | 5.06 s | 0.570×, 0.556× | — | 1 |
| track 4 | 2.81 s | 1 | — | — |

On dense, the verified I/O costs nothing. On sparse, the Kraken `refine_sg` core makes track 2 the fastest proved sparse entrant.

**Host load.** When the request arrived, the host was swamped (load average 192, with one lake build using about 50 cores). I waited 310 s until the quietest CPU was under 5% busy.
- **Dense:** CPU 179 was 9% busy over the selection window, 20.5% in the before-sample and 10% after.
- **Sparse:** CPU 110 was 14% busy before and 28% after.
- **Effect:** the load average was 77–139, but the paired ratios held. clpair against track 4 is 1.175× here and 1.178× in frame 20, and sgscan is 0.780× here and 0.777× in frame 20.

### Frame 22 (dense): track 1 bcrep, including bcpair

The artifact is track 1's `bcrep`, from opt/track1 @ 3f3fa77: bestcell keeps cell representatives and tests a pair by shift and xor. It includes the earlier `bcpair` (41d9183, documented in 634fa6f), in which bestcell tests a two-member cell by two bit tests. bcpair never had its own frame, so its guard build is drawn as an extra light-blue curve that separates the two changes. Both are aligned.

| Build | sha256 | Guard log (opt-track1) |
|---|---|---|
| bcrep | `5b36681e8f0d2a475259691e68f0556723b9239237f94916db677e4432397c88` | `.lake/guard-br-dense.log` 68782–68786 |
| bcpair only | `110f38beacfd02b7845e4ab229aaa3a0e887ba6cdc8aa047f0166a31b3a833f0` | `.lake/guard-bp-dense.log` 68782–68786 |

Both guards (run by `.lake/tools/guards.sh`) show only [propext, Classical.choice, Quot.sound], then "Full C proof passed". Sparse is unchanged from frame 21: the 3f3fa77 sparse guard ELF is `63b70ffd…`, the frame-20 sgscan.

**Run.** [runs/frame22-dense](runs/frame22-dense) has 5 entrants and 10 rounds. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs clpair (geomean, total) | vs track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 bcrep | 8.56 s | 1.259×, 1.631× | 1.068×, 1.137× | 0.937×, 1.017× |
| track 2 frame 21 | 8.71 s | 1.344×, 1.603× | — | 1 |
| track 1 bcpair only | 8.79 s | 1.235×, 1.589× | 1.048×, 1.108× | — |
| track 1 clpair (frame 20) | 9.74 s | 1.179×, 1.434× | 1 | — |
| track 4 | 13.96 s | 1 | — | — |

bcrep on top of bcpair adds 1.019× (geomean) and 1.026× (total). Track 1 now leads track 2 on total time but still trails it by geomean.

**Host load.** Before starting, `ps` showed two lake builds using about 28 of the 192 CPUs, and the load average was 61. CPU 142 was 6% busy before and 1.5% after, and the load average fell from 132 to 36 during the run. The paired ratios held: clpair against track 4 is 1.179× here and 1.178× in frame 20, and track 2 is 1.344× here and 1.340× in frame 21.

### Frame 23 (dense): track 3 iteration 0

Track 3 joins with its iteration-0 baseline from opt/track3 @ 56feb86. It is a proved ELF meant to run the same instructions as track 4, and it is labelled "track 3 iter 0" (purple).
- **ELF:** `f4234e154aca18d2a721b85aa0accaafeb36f5bee3a81bb3e5ad1582cd94d105`, copied from `.lake/verified-opt/track3/frames/f4234e15/dense`. I checked the hash.
- **Theorem:** `Track3.dense_elf_correct`. The coordinator reports that check_trust passes on 30867 constants with only the standard axioms; I did not re-run it.
- **Static comparison with track 4:** the text, data and bss sizes are identical. The disassembly is not identical even with addresses masked, and the symbol tables differ (55 symbols against 77), so this comparison does not establish instruction identity.

**Run.** [runs/frame23-dense](runs/frame23-dense) interleaves track 3, track 4, track 1 bcrep (frame 22) and track 2 (frame 21) for 8 rounds. Every output matched the expected output. Sparse frame 23 is identical to frame 21.

| Entrant | Total of medians | vs track 4 (geomean, total) |
|---|---:|---:|
| track 1 bcrep | 8.70 s | 1.255×, 1.626× |
| track 2 frame 21 | 8.76 s | 1.342×, 1.613× |
| track 3 iter 0 | 14.13 s | 1.000×, 1.000× |
| track 4 | 14.14 s | 1 |

As expected, the track 3 and track 4 curves coincide. The per-instance ratio (track 4 time / track 3 time) has a median of 1.000, a 5–95% range of 0.992–1.006, and a full range of 0.968–1.047.

**Host load.** The load average was 41–66. CPU 56 was idle before and after. The paired ratios held: bcrep against track 4 is 1.255× here and 1.259× in frame 22, and track 2 is 1.342× here and 1.344× in frame 22.

### Frame 24 (dense and sparse): track 2 check20, rebased onto track 1 634fa6f

**Track 2 is now on track 1's C at opt/track1 634fa6f, and its functions are now 64-byte aligned.** 634fa6f brings clistca/sgloops, bcpair, the token grammar and alignment. It does not include track 1's later bcrep (3f3fa77). The dense `refine_cells` also gains an "ends" fast path for windows whose interior words are zero. The trusted harness is unchanged: `io_stdio.c` `d5d96d88…`, `nv_io.c` `e94416cc…` and `zalloc.c` `e7cb4571…` are identical at 5e13bd2, 634fa6f and 98cb581.

- **Source:** opt/track2 @ 98cb581, built into `.lake/t2-check20`. The relevant commits are the merge ad028fe, the ends path 87fe472 (proof d5c2aa7), alignment 55c7fb3, and the token-grammar input matching 4ccb76d.
- **ELFs:** dense `bcd664c9a2bb8ca7778279d20615c875e91309d95f41c5bc729e4ba2eebd27bd`, sparse `1aa6e3a6879b83af8a2164b6ef71d18f46e5fe56692f030ad2dad5ad8e4c1072`. Both match `experiments/hybrid/SHA256SUMS` at 98cb581. I copied them to `.lake/verified-opt/track2-check20/` and checked the hashes of the copies. The sidecar hashes are in `frames.json`.
- **Theorems:** `NautyVerified.Hybrid.densenauty_track2` and `NautyVerified.Hybrid.Sparse.sparsenauty_track2`. Neither takes hypotheses.
- **Audit:** `.lake/t2-check20.log` lines 226717–226718 show only [propext, Classical.choice, Quot.sound] for both theorems. Line 299711 shows that the trust check passed on 929630 constants. Lines 201631 and 201635 show that 75 dense and 93 sparse functions were aligned to 64 bytes, and in each case the alignment check found only `.align` lines changed.
- **Sparse composition:** track 1's sgscan lives inside `refine_sg`, which track 2 replaces with Kraken assembly. So on sparse, the rebase brings only sgloops and alignment.

**Run.** [runs/frame24-dense](runs/frame24-dense) has 5 entrants and 10 rounds, and [runs/frame24-sparse](runs/frame24-sparse) has 4 entrants and 8 rounds. Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 bcrep (geomean, total) | vs frame-21 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check20 | 7.23 s | 1.530×, 1.939× | 1.219×, 1.187× | 1.141×, 1.207× |
| track 1 bcrep (frame 22) | 8.58 s | 1.255×, 1.633× | 1 | — |
| track 2 frame 21 | 8.72 s | 1.340×, 1.606× | — | 1 |
| track 3 iter 0 (frame 23) | 13.99 s | 1.000×, 1.001× | — | — |
| track 4 | 14.01 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 sgscan (geomean, total) | vs frame-21 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check20 | 3.02 s | 0.834×, 0.930× | 1.071×, 1.070× | 1.007×, 1.016× |
| track 2 frame 21 | 3.07 s | 0.828×, 0.915× | — | 1 |
| track 1 sgscan (frame 20) | 3.24 s | 0.778×, 0.869× | 1 | — |
| track 4 | 2.81 s | 1 | — | — |

On dense, track 2 now leads track 1 on both geomean and total. The track 2 lead had estimated, by cycle counts, 1.23× over bcpair on dense and 1.08× over sgscan on sparse. Measured against bcrep, which is a little faster than bcpair, dense is 1.219× by geomean; sparse is 1.071× against sgscan. Sparse still trails track 4.

**Host load.** The load average was 63–98 throughout, with a large lake build and several Lean processes running.
- **Dense:** CPU 139 was 6.5% busy before and 5.9% after, and the load average went from 79 to 63.
- **Sparse:** I waited 270 s for a quiet CPU. CPU 191 was 3.1% busy before and 1.5% after, and the load average went from 98 to 75.
- **Effect:** the paired ratios held. On dense, frame-21 track 2 against track 4 is 1.340× (1.342× in frame 23), bcrep is 1.255× (1.255×) and track 3 is 1.000×. On sparse, frame-21 track 2 is 0.828× (0.828×) and sgscan is 0.778× (0.780×).

### Frame 25 (dense): track 2 check21, on track 1's bcrep

**Track 2's C base is now opt/track1 9054a47, which includes bcrep.** The trusted harness is unchanged at 06927cb: `io_stdio.c` `d5d96d88…`, `nv_io.c` `e94416cc…` and `zalloc.c` `e7cb4571…`. Sparse frame 25 is identical to frame 24. Check21's sparse change is under 1%, and check22, a further sparse change, is close behind.

- **Source:** opt/track2 @ 06927cb, built into `.lake/t2-check21`. The bcrep merge is 9afadf3. 06927cb's own change, a re-encoding of 15 cold instructions in `refine_sg.S`, affects sparse only. The docs commit 84fb6d6 records the check21 hashes. 88be4ec, which lies between 06927cb and 84fb6d6, also changes only `refine_sg.S`.
- **ELF:** `c266a74ce42efbc0ae2d62b6c52a291f13a10225cd5de386cfad9bd37f39a930`. It matches `experiments/hybrid/SHA256SUMS` at 84fb6d6. I copied it to `.lake/verified-opt/track2-check21/` and checked the hash of the copy. Its `refine_cells` (`cells.o`) and `nextelement` (`leaf.o`) objects are byte-identical to check20's; only the CompCert-compiled `dense.o` changes.
- **Audit:** `.lake/t2-check21.log` line 226722 shows that `densenauty_track2` depends only on [propext, Classical.choice, Quot.sound]. Line 299709 shows the same for `densenauty_track2_correct`, and line 299715 shows that the trust check passed on 932769 constants. Line 201635 shows that 75 dense functions were aligned to 64 bytes.

**Run.** [runs/frame25-dense](runs/frame25-dense) has 4 entrants and 8 rounds. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 bcrep (geomean, total) | vs frame-24 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check21 | 6.94 s | 1.573×, 2.004× | 1.250×, 1.228× | 1.025×, 1.033× |
| track 2 check20 (frame 24) | 7.17 s | 1.534×, 1.940× | — | 1 |
| track 1 bcrep (frame 22) | 8.53 s | 1.258×, 1.633× | 1 | — |
| track 4 | 13.92 s | 1 | — | — |

From cycle counts, the track 2 lead had estimated 1.033× over check20 and 1.237× over bcrep. The measured values are 1.025× by geomean (1.033× by total) and 1.250×. The track 3 curve in this frame is drawn from frame 24's run.

**Host load.** The first run picked CPU 32, which was 0% busy before the run and 58% after. Its check20 ratio, 1.536× against track 4, was 0.006 off frame 24's value. I kept that run as [runs/frame25-dense-busy](runs/frame25-dense-busy) and re-ran.
- **Re-run:** CPU 131 was 0% busy before and 18% after, and the load average went from 36 to 56.
- **Agreement:** the two runs agree to within 0.002 on every ratio.
- **Paired ratios held:** check20 against track 4 is 1.534× (1.530× in frame 24), and bcrep is 1.258× (1.255×).

### Frame 26 (sparse): track 2 check22, Kraken `refine_sg` layout and sort rotation

Only track 2's Kraken-proved `refine_sg_pure` assembly changes. Dense frame 26 is identical to frame 25.

- **Source:** opt/track2 @ 88be4ec, built into `.lake/t2-check22`. The docs commit d324f00 records the check22 hashes.
- **Change since check20:** `refine_sg.S` changes in two ways.
  - 06927cb gives 15 cold instructions long encodings so that the hot loops stay within 64-byte lines.
  - 88be4ec rotates the shellsort loops and updates the Kraken proof.
- **Unchanged parts:** `sg.o` is the only object that differs from check20. `sparse.o`, `sparse.s`, `asm.json` and `leaf.o` are byte-identical. The trusted harness is unchanged.
- **ELF:** `985c494765bc8230ff1f6dd25fc4839eed5e8aa751077e71363984658fac9f6a`. It matches `experiments/hybrid/SHA256SUMS` at d324f00. I copied it to `.lake/verified-opt/track2-check22/` and checked the hash of the copy.
- **Audit:** `.lake/t2-check22.log` line 226715 shows that `sparsenauty_track2` depends only on [propext, Classical.choice, Quot.sound]. Line 299707 shows the same for `sparsenauty_track2_correct`, and line 299709 shows that the trust check passed on 932770 constants.

**Run.** [runs/frame26-sparse](runs/frame26-sparse) has 4 entrants and 8 rounds. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 sgscan (geomean, total) | vs frame-24 track 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check22 | 2.97 s | 0.839×, 0.942× | 1.078×, 1.084× | 1.005×, 1.013× |
| track 2 check20 (frame 24) | 3.01 s | 0.834×, 0.930× | — | 1 |
| track 1 sgscan (frame 20) | 3.22 s | 0.778×, 0.869× | 1 | — |
| track 4 | 2.80 s | 1 | — | — |

From cycle counts, the track 2 lead had estimated about 1.018× over check20. The measured gain is 1.005× by geomean and 1.013× by total. Sparse still trails track 4.

**Host load.** CPU 120 was 3.0% busy before and 3.7% after, and the load average went from 51 to 61. The paired ratios held: check20 against track 4 is 0.834× (0.834× in frame 24), and sgscan is 0.778× (0.778×).

### Frame 27 (dense and sparse): track 1 cellend (dense) and bcprune (sparse)

The artifacts are track 1's guard tag `ce`, from opt/track1 @ 6c00f21. The `TRACK1.md` section on them is at 254e75e. The coordinator cited the docs commit as d60ac24, but that hash resolves neither in the opt-track1 worktree nor in the main repository.
- **Dense, `cellend`:** refine keeps each cell's end in the upper half of `bucket` (3511d22). It sits on top of bcrep.
- **Sparse, `bcprune`:** `bestcell_sg` counts only the cells that could beat the best so far (26ebd35). It sits on top of sgscan.
- **Precondition:** refine's internal precondition now carries n < 2^30 − 1, because `2*n+2` must fit in an `int`. It is derived from n ≤ maxN at the top level, and no statement changed.

| Build | sha256 | Guard log (opt-track1) |
|---|---|---|
| cellend (dense) | `2fbb62aadf9402c58baf2337d9e3d4a4ed66660fe70d007a120b769ba5fc3436` | `.lake/guard-ce-dense.log` 68836–68840 |
| bcprune (sparse) | `9efadae989227290e3bcaff473487c0b7dc34b5b6b80d8d8342cc57597fe9984` | `.lake/guard-ce-sparse.log` 70719–70723 |

- **Guard output:** both guards show `candidateCertified` depending only on [propext, Classical.choice, Quot.sound], then "Full C proof passed", then 76 (dense) and 96 (sparse) functions aligned to 64 bytes.
- **End-to-end theorems:** opt-track1 `.lake/axioms-ce.log` (lines 1–13) shows that all 11 `endToEndTheorems` from `scripts/check_trust.lean` depend only on [propext, Classical.choice, Quot.sound], and the log ends with `exit 0`. Track 1 made it with a fresh lake build at 254e75e in a separate worktree; 254e75e differs from 6c00f21 only in `TRACK1.md`. On dense, the 11 include `densenauty_binary_correct`, `densenauty_compiled_binary_correct` and `densenauty_compiles_and_is_correct`, and on sparse `sparsenauty_binary_correct`, `sparsenauty_compiled_binary_correct` and `sparsenauty_compiles_and_is_correct`.
- **Trusted harness:** unchanged.
- **Uncommitted edit:** opt-track1 has an uncommitted `c_source.py` edit that adds new candidates. It was saved after both guard logs were written and does not change these builds.
- **Copies:** I copied both ELFs and checked their hashes.

**Run.** [runs/frame27-dense](runs/frame27-dense) and [runs/frame27-sparse](runs/frame27-sparse) each have 4 entrants and 8 rounds. Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 bcrep (geomean, total) | vs track 2 check21 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check21 (frame 25) | 6.95 s | 1.573×, 2.004× | — | 1 |
| track 1 cellend | 7.72 s | 1.368×, 1.804× | 1.086×, 1.105× | 0.869×, 0.900× |
| track 1 bcrep (frame 22) | 8.53 s | 1.259×, 1.633× | 1 | — |
| track 4 | 13.94 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 sgscan (geomean, total) | vs track 2 check22 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check22 (frame 26) | 3.02 s | 0.841×, 0.943× | — | 1 |
| track 1 bcprune | 3.10 s | 0.832×, 0.920× | 1.065×, 1.058× | 0.989×, 0.975× |
| track 1 sgscan (frame 20) | 3.27 s | 0.781×, 0.870× | 1 | — |
| track 4 | 2.85 s | 1 | — | — |

From cycle counts, the track 1 lead had estimated 1.095× over bcrep on dense and 1.063× over sgscan on sparse. The measured gains are 1.086× and 1.065× by geomean. Track 2 still leads on both sides, by about 13% on dense and about 1% on sparse (geomean). The track 3 curve is drawn from frame 24's run.

**Host load.**
- **Dense:** CPU 180 was idle before and 0.5% busy after, and the load average went from 81 to 61.
- **Sparse, first attempt:** it picked CPU 132 at 27.8% busy, so I stopped it at once and kept its log as `.lake/verified-opt/frame27-sparse-aborted.log`.
- **Sparse, second attempt:** I waited 410 s for a quiet CPU, while the load average was 199 and a lake build was using about 57 cores. CPU 131 was 3.6% busy before and 14.9% after, and the load average went from 105 to 83.
- **Paired ratios held:**
  - dense: bcrep against track 4 is 1.259× (1.258× in frame 25), and check21 is 1.573× (1.573×);
  - sparse: sgscan is 0.781× (0.778× in frame 26), and check22 is 0.841× (0.839×).

### Frame 28 (dense and sparse): track 1 chexit, cheapautom's early exit

The artifacts are track 1's guard tag `chx`, from opt/track1 @ ecf5808. The code commits are 4f8c5f2 (candidate), 8a9b57a (re-transcribed Clight), 324b314 (the RTL snapshot for `cheapautom_sg`, which dense shares) and ecf5808 (proof). The docs are at 73f79d2.
- **Change:** `cheapautom` and `cheapautom_sg` return FALSE as soon as their final test must fail. The C change is one line in each of `naugraph.c` and `nausparse.c`. It sits on top of cellend (dense) and bcprune (sparse).
- **Dense:** per the track 1 lead, the dense ELF changes mainly because it shares cheapautom's allocation certificate.
- **Trusted harness:** unchanged.

| Build | sha256 | Guard log (opt-track1) |
|---|---|---|
| chexit (dense) | `24a4eb4bfbc93d9878858b60100bb499ad38cfbab096b1394773138d40f4f623` | `.lake/guard-chx-dense.log` 68836–68840 |
| chexit (sparse) | `faae10294de681e76f46445c79043ac16970065468ae62f092a7cbdbc5d2939f` | `.lake/guard-chx-sparse.log` 70719–70723 |

- **Guard output:** both guards show `candidateCertified` depending only on [propext, Classical.choice, Quot.sound], then "Full C proof passed", then 76 (dense) and 96 (sparse) functions aligned to 64 bytes.
- **End-to-end theorems:** in `.lake/guard-chx-axioms.log`, lines 4–17, all 11 `endToEndTheorems` depend only on [propext, Classical.choice, Quot.sound]. One entry, `sparsenauty_compiles_and_is_correct_of_backend`, wraps across three lines. The log ends with `exit 0`.
- **Copies:** I copied both ELFs and checked their hashes.

**Run.** [runs/frame28-dense](runs/frame28-dense) and [runs/frame28-sparse](runs/frame28-sparse) each have 4 entrants and 8 rounds. Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 cellend (geomean, total) | vs track 2 check21 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check21 (frame 25) | 6.95 s | 1.572×, 2.005× | — | 1 |
| track 1 chexit | 7.65 s | 1.374×, 1.820× | 1.006×, 1.009× | 0.874×, 0.908× |
| track 1 cellend (frame 27) | 7.72 s | 1.365×, 1.804× | 1 | — |
| track 4 | 13.93 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 bcprune (geomean, total) | vs track 2 check22 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 chexit | 2.93 s | 0.846×, 0.948× | 1.019×, 1.029× | 1.008×, 1.004× |
| track 2 check22 (frame 26) | 2.94 s | 0.840×, 0.944× | — | 1 |
| track 1 bcprune (frame 27) | 3.02 s | 0.830×, 0.921× | 1 | — |
| track 4 | 2.78 s | 1 | — | — |

From cycle counts, the track 1 lead had estimated 1.009× (dense) and 1.033× (sparse) over ce. The measured gains are 1.006× and 1.019× by geomean, or 1.009× and 1.029× by total. On sparse, track 1 now narrowly leads track 2, by 1.008× by geomean and 1.004× by total. On dense, track 2 still leads by about 13%. The track 3 curve is drawn from frame 24's run.

**Host load.**
- **Dense:** CPU 180 was 2.0% busy before and after, and the load average went from 45 to 52.
- **Sparse:** CPU 159 was 3.1% busy before and 8.7% after, and the load average went from 50 to 47.
- **Paired ratios held:**
  - dense: cellend against track 4 is 1.365× (1.368× in frame 27), and check21 is 1.572× (1.573×);
  - sparse: bcprune is 0.830× (0.832×), and check22 is 0.840× (0.841×).

### Frame 29 (dense): track 3 iteration 1, `t3_refine` in assembly

Track 3's iteration 1, from opt/track3 @ a7c25255, replaces `t3_refine` with pure hand-written assembly. Sparse frame 29 is identical to frame 28.
- **ELF:** `dd34893a00323526b3ef272c774e4731c10f77223a9b433b475437313eab18f7`. It matches `experiments/verified-opt/track3/receipt.json` at a7c25255. I copied it from `.lake/verified-opt/track3/frames/dd34893a/dense` and checked the hash of the copy.
- **Audit:** `~/track3-scratch/logs/check_trust1.log` line 118617 shows that `Track3.dense_elf_correct` depends only on [propext, Classical.choice, Quot.sound]. Line 118626 shows that the trust check passed on 35355 constants, and lines 118630–118631 read "track 3 dense trust check passed" and "EXIT 0".

**Run.** [runs/frame29-dense](runs/frame29-dense) has 5 entrants and 10 rounds. This was the third attempt, and every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 3 iter 0 (geomean, total) |
|---|---:|---:|---:|
| track 2 check21 (frame 25) | 7.35 s | 1.558×, 1.994× | — |
| track 1 chexit (frame 28) | 8.08 s | 1.365×, 1.813× | — |
| track 3 iter 1 | 9.21 s | 1.474×, 1.591× | 1.478×, 1.595× |
| track 3 iter 0 (frame 23) | 14.69 s | 0.997×, 0.998× | 1 |
| track 4 | 14.65 s | 1 | — |

- **Against track 3 iteration 0:** from cycle counts, the track 3 lead had estimated 1.530× by geomean and 1.624× by total. The measured values are 1.478× and 1.595×.
- **Against tracks 1 and 2:** track 3 iteration 1 beats track 1 chexit by geomean (1.080×) but not by total (0.878×). It trails track 2 check21 (0.946× by geomean, 0.798× by total).

**Host load. These carried-over ratios are about 1% lower than in frame 28.** The host was heavily loaded throughout, with load averages of 75–210 and lake builds using 30–57 cores.
- **First run:** kept as [runs/frame29-dense-busy](runs/frame29-dense-busy). CPU 122 was 15% busy.
- **Second run:** kept as [runs/frame29-dense-busy2](runs/frame29-dense-busy2). CPU 162 was 76% busy after.
- **Aborted start:** a start on CPU 108, which was 10.6% busy, was stopped.
- **Third run:** before it, I waited until the load average fell below 80. CPU 164 was 5% busy before and 9% after, and the load average went from 74 to 61.
- **Carried-over ratios:** in all three completed runs, the carried-over ratios came out low. Check21 against track 4 was 1.550–1.560× (1.572× in frame 28), chexit was 1.359–1.365× (1.374×), and track 4's total was 14.2–14.65 s (13.93 s).
- **Track 3:** its ratios agree across the three runs to within 0.004: 1.474–1.478× against track 4 and 1.475–1.479× against iteration 0.

### Frame 30 (dense): track 2 check23, `refine_trivial` in Kraken-proved assembly

Track 2's check23, from opt/track2 @ 65fc2ab6, makes `refine_trivial` the third replaced dense routine. It is now hand-written assembly (`asm/refine_trivial.S`), proved with Kraken. Sparse frame 30 is identical to frame 28.
- **ELF:** `9f230c2c2fe451e7ac0965b9d69929d5116afc224e9422c30b8bb264e6f5a1fa`. It matches `experiments/hybrid/SHA256SUMS` at d8daa172. I copied it to `.lake/verified-opt/track2-check23/` and checked the hash of the copy.
- **Objects:** `cells.o` and `leaf.o` are byte-identical to check21's.
- **Trusted harness:** unchanged.
- **Audit:** `.lake/t2-check23.log` line 230036 shows that `densenauty_track2` depends only on [propext, Classical.choice, Quot.sound]. Line 303023 shows the same for `densenauty_track2_correct`, and line 303029 shows that the trust check passed on 933778 constants.

**Run.** [runs/frame30-dense](runs/frame30-dense) has 5 entrants and 10 rounds. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs check21 (geomean, total) | vs track 1 chexit (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check23 | 6.24 s | 1.728×, 2.291× | 1.107×, 1.153× | 1.266×, 1.268× |
| track 2 check21 (frame 25) | 7.19 s | 1.561×, 1.988× | 1 | — |
| track 1 chexit (frame 28) | 7.91 s | 1.365×, 1.808× | — | 1 |
| track 3 iter 1 (frame 29) | 8.94 s | 1.476×, 1.598× | — | — |
| track 4 | 14.29 s | 1 | — | — |

From cycle counts, the track 2 lead had estimated 1.156× over check21 and 1.290× over track 1 cellend. The measured values are 1.107× over check21 by geomean (1.153× by total) and 1.266× over chexit. Against track 3 iteration 1, check23 is 1.171× faster by geomean and 1.434× by total.

**Host load.** CPU 127 was 5% busy before the run and 70% after, and the load average went from 61 to 100. The carried-over ratios match frame 29: check21 against track 4 is 1.561× (1.558× in frame 29), chexit is 1.365× (1.365×) and track 3 iteration 1 is 1.476× (1.474×). Like every frame-29 run, they are about 1% below frame 28's 1.572× and 1.374×.

### Frame 31 (dense and sparse): track 1 blk, block-shim I/O

**The trusted base changed at this frame. This completes the user's decision 6 (verified I/O).** All buffering, end-of-input handling, number parsing and number formatting is now verified C in `c/harness/nv_io.c` (`nv_read`, `nv_read_ints`, `nv_put`, `nv_put_ints`, `nv_flush`). The trusted shim `c/harness/io_stdio.c` is now only `nv_sysread`, `nv_syswrite` and `nv_fail` over two volatile buffers. Unlike earlier frames, `io_stdio.c` and `nv_sys.h` changed on purpose.

The artifacts are track 1's guard tag `blk`, from opt/track1 @ 5a02aae0. The C changes are in f2bab3f7 and 1a9d58fb (csyntax), and the docs are in `experiments/optimization/TRACK1.md`, section "Block-shim I/O". The candidate is otherwise chexit (frame 28).

**The trusted shim, before and after** (`git diff ecf5808 5a02aae0 -- c/harness/io_stdio.c c/harness/nv_sys.h`):
- **Removed:** `nv_getc` and `nv_putc`, the shim's 64 KiB input and output buffers, its end-of-file flag and its `atexit` flush. `nv_fail` no longer flushes the output before exiting.
- **Added:**
  - two `NV_CAP`-byte (32768) buffers, `nv_inbuf` and `nv_outbuf`, declared `extern volatile` to the verified program;
  - `nv_sysread(buf, cap)`: `read(0, nv_inbuf, cap)`, retried on EINTR;
  - `nv_syswrite(buf, len)`: writes `nv_outbuf[0..len)` to standard output, continuing after short writes and EINTR;
  - `nv_fail`: writes "nv_read: malformed input" to standard error and calls `_exit(2)`.
- **Deliberate behaviour change:** on malformed input, output that the verified code has buffered since its last flush is no longer written before the program exits with status 2. With chexit it was written out first. This is intended: malformed input is outside the theorem, which covers only valid `InputText`, and exit status 2 is the signal for it.
- **Exit statuses:**
  - 2: malformed input;
  - 3: `read` or `write` fails (including the standard-error write in `nv_fail`);
  - 4 (new): a call with the wrong buffer, or with `cap`/`len` outside 0..`NV_CAP`. The new theorems `densenauty_shim_calls_ok` and `sparsenauty_shim_calls_ok` prove this never happens.
- **New assumption:** the verified program touches the buffers only by volatile byte loads and stores, which CompCert records as events. The trust assumption is that the volatile buffers behave as ordinary memory shared with read(2) and write(2). The statement's `writes` and `Consistent` read the trace under exactly this assumption.
- **Hashes** (`git show <commit>:c/harness/<file> | sha256sum`, ecf5808 → 5a02aae0):
  - `io_stdio.c`: `d5d96d88…` → `1df37ed2…`;
  - `nv_sys.h`: `96f171a0…` → `84ad887f…`;
  - `nv_io.c` (verified, as since frame 18): `e94416cc…` → `0601b013…`;
  - `zalloc.c`: `e7cb4571…`, unchanged.
- **The statement:** `densenauty_binary_correct` and `sparsenauty_binary_correct` are unchanged as text, but the definitions under them changed. The models of `nv_sysread` and `nv_syswrite` (`Statement/IOModel.lean`) replace those of `nv_getc` and `nv_putc`. An unwritten or unknown output byte contributes the value 256, so `writes t = render …` cannot hold vacuously. Two non-vacuity theorems, `densenauty_reference_exists` and `sparsenauty_reference_exists`, show that for every input text and every chunking of it the binary has a terminating behaviour that produces the expected output.

| Build | sha256 | Guard log (opt-track1) |
|---|---|---|
| blk (dense) | `8881f6672acd6cbe56971f5be64704fcd82bccaae605ead47baa4ca38c62b140` | `.lake/guard-blk-dense.log` 69413–69417 |
| blk (sparse) | `2d20e1993e8c39bcae9a943e9de8f71c52f92e8e2aa2c634dfc7c73a80f94770` | `.lake/guard-blk-sparse.log` 71524–71528 |

- **Guard output:** both guards show `candidateCertified` depending only on [propext, Classical.choice, Quot.sound], then "Full C proof passed", then 79 (dense) and 99 (sparse) functions aligned to 64 bytes. Both logs end with `exit 0`.
- **End-to-end theorems:** in `.lake/guard-blk-axioms.log`, lines 4–20, all 15 end-to-end theorems depend only on [propext, Classical.choice, Quot.sound]. These are the original 11 plus `densenauty_shim_calls_ok`, `densenauty_reference_exists`, `sparsenauty_shim_calls_ok` and `sparsenauty_reference_exists`. One entry, `sparsenauty_compiles_and_is_correct_of_backend`, wraps across three lines. The log ends with `exit 0`.
- **Trust check:** `.lake/blk/check-trust-blk.log` line 71712: "trust check passed: 900481 constants", with the 15 theorems listed at lines 71697–71711. The log ends with `exit 0`.
- **Copies:** I copied both ELFs with their `asm.json`, `names.json` and `.s` files and checked the hashes.

**Run.** [runs/frame31-dense](runs/frame31-dense) has 5 entrants and 10 rounds, and [runs/frame31-sparse](runs/frame31-sparse) has 4 entrants and 8 rounds. Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 chexit (geomean, total) | vs track 1 blk (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check23 (frame 30) | 6.11 s | 1.736×, 2.304× | 1.267×, 1.267× | 1.243×, 1.253× |
| track 1 blk | 7.65 s | 1.397×, 1.838× | 1.019×, 1.011× | 1 |
| track 1 chexit (frame 28) | 7.74 s | 1.371×, 1.819× | 1 | — |
| track 3 iter 1 (frame 29) | 8.77 s | 1.482×, 1.604× | 1.081×, 0.882× | 1.060×, 0.873× |
| track 4 | 14.07 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs track 1 chexit (geomean, total) | vs track 2 check22 (geomean, total) |
|---|---:|---:|---:|---:|
| track 1 blk | 2.68 s | 0.906×, 1.039× | 1.065×, 1.095× | 1.072×, 1.101× |
| track 1 chexit (frame 28) | 2.94 s | 0.851×, 0.948× | 1 | 1.007×, 1.005× |
| track 2 check22 (frame 26) | 2.95 s | 0.845×, 0.944× | 0.993×, 0.995× | 1 |
| track 4 | 2.78 s | 1 | — | — |

The verified block I/O is faster than chexit's trusted byte shim on both sides. From cycle counts, the track 1 lead had estimated 1.030× (dense) and 1.130× (sparse) by geomean, and 1.016× and 1.120× by total. The measured gains are 1.019× and 1.065× by geomean, and 1.011× and 1.095× by total. On sparse, track 1 now leads track 2 check22 by 1.072× by geomean. It is also the first track 1 sparse build to beat track 4 by total (1.039×), though not by geomean (0.906×). On dense, track 2 check23 still leads track 1 by 1.243× by geomean.

**Host load.**
- **Dense:** CPU 17 was 2.5% busy before and 93% after, and the load average went from 56 to 101.
- **Sparse:** after the dense run the load average rose to about 220, because of a lake build using about 46 cores. I waited until it fell below 80 (`.lake/verified-opt/wait-frame31-load.log`). CPU 101 was then 0.5% busy before and 18% after, and the load average went from 72 to 60.
- **Do the carried-over ratios return to frame 28's level?** Mostly, yes.
  - Dense: chexit against track 4 is 1.371×. That is 1.374× in frame 28 and 1.365× in frames 29–30. Check23 is 1.736× (1.728× in frame 30), and track 3 iteration 1 is 1.482× (1.474–1.476×). Track 4's total is 14.07 s (13.93 s in frame 28, 14.29 s in frame 30). Check21, the entrant that frame 30 flagged, is not in this run.
  - Sparse: chexit is 0.851× (0.846× in frame 28), check22 is 0.845× (0.840×), and track 4's total is 2.78 s (2.78 s).

### Frame 32 (dense): track 3 iteration 2, `t3_targetcell` in assembly

Track 3's iteration 2, from opt/track3 @ 4b82d7dc, adds `t3_targetcell` as hand-written assembly on top of iteration 1. Sparse frame 32 is identical to frame 31. The coordinator asked for this after frame 31's dense run had started, so it is a separate frame.
- **ELF:** `c6b654f965e9dcd08cf4eaab8cc2986f17fd9eda8e9a7e30912bb785038234f2`. It matches `experiments/verified-opt/track3/receipt.json` at 4b82d7dc. I copied it from `.lake/verified-opt/track3/frames/c6b654f9/dense` and checked the hash of the copy.
- **Audit:** `~/track3-scratch/logs/check_trust2.log` line 122881 shows that `Track3.dense_elf_correct` depends only on [propext, Classical.choice, Quot.sound]. Line 122890 shows that the trust check passed on 37540 constants. Lines 122893–122895 record the built ELF's hash (`c6b654f9…`), then "track 3 dense trust check passed" and "EXIT 0".

**Run.** [runs/frame32-dense](runs/frame32-dense) has 5 entrants and 10 rounds. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 3 iter 1 (geomean, total) | vs track 2 check23 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check23 (frame 30) | 6.03 s | 1.736×, 2.307× | 1.171×, 1.438× | 1 |
| track 3 iter 2 | 6.84 s | 1.653×, 2.033× | 1.115×, 1.267× | 0.952×, 0.881× |
| track 1 blk (frame 31) | 7.57 s | 1.395×, 1.839× | 0.941×, 1.146× | 0.804×, 0.797× |
| track 3 iter 1 (frame 29) | 8.67 s | 1.483×, 1.604× | 1 | 0.854×, 0.696× |
| track 4 | 13.91 s | 1 | — | — |

From cycle counts, the track 3 lead had estimated 1.123× by geomean and 1.272× by total over iteration 1. The measured values are 1.115× and 1.267×. Track 3 iteration 2 now beats track 1 blk both by geomean (1.185×) and by total (1.106×), and is second to track 2 check23 (0.952× by geomean, 0.881× by total).

**Host load.** CPU 179 was 0.5% busy before and 3% after, and the load average went from 57 to 59. The carried-over ratios reproduce frame 31: track 3 iteration 1 is 1.483× against track 4 (1.482× in frame 31), check23 is 1.736× (1.736×) and blk is 1.395× (1.397×). Track 4's total is 13.91 s, its quiet-host level.

### Frame 33 (dense and sparse): track 2 check24, track 1's cellend, bcprune and chexit merged

Track 2's check24 is from opt/track2 @ fc24d820, with docs (TRUST.md, SHA256SUMS) at ca1f0dc0. It merges track 1's cellend (dense), bcprune (sparse) and chexit (both) into track 2's C. It also ports cellend's `posp` cell ends (`bucket + (n+2)`) into both Kraken-proved dense routines, `refine_cells.S` and `refine_trivial.S`.
- **Trusted harness: check24 still uses the pre-blk trusted byte shim, the same as track 1 chexit, not frame 31's block shim.** At fc24d820 the hashes are `io_stdio.c` `d5d96d88…`, `nv_sys.h` `96f171a0…`, `nv_io.c` `e94416cc…` and `zalloc.c` `e7cb4571…`, all as at ecf5808. So track 2's and track 1's trusted I/O differ in this frame.
- **ELFs:** dense `9b09335ff3eb5cf59bba971b0eda0039c24cb9a0794cfd9530d94d7242fa61c2`, sparse `ada9f53b8698b289c6dde12585fd2319debde12cd1f4aa768d3c6ef0b378d202`. Both match `experiments/hybrid/SHA256SUMS` at ca1f0dc0, as do both `asm.json` files. I copied them to `.lake/verified-opt/track2-check24/` and checked the hashes of the copies.
- **Objects:**
  - dense: `cells.o` and `triv.o` change (posp), and `leaf.o` is unchanged;
  - sparse: `sg.S`, `sg.o` and `leaf.o` are byte-identical to check22's, so only the sparse C changed.
- **Audit:** in `.lake/t2-check24.log`:
  - lines 230735–230736: `sparsenauty_track2` and `densenauty_track2` depend only on [propext, Classical.choice, Quot.sound];
  - lines 303793 and 303797: the same for the two `_correct` theorems;
  - line 303799: the trust check passed on 936574 constants;
  - lines 201707 and 201712: 74 (dense) and 93 (sparse) functions are aligned to 64 bytes.
- **Worktree:** opt-track2 has an uncommitted merge in progress, staged at 19:26. That is after the ELFs (18:56) and the log (19:23).

**Run.** [runs/frame33-dense](runs/frame33-dense) has 5 entrants and 10 rounds; it is the second attempt. [runs/frame33-sparse](runs/frame33-sparse) has 4 entrants and 8 rounds. Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs check23 (geomean, total) | vs track 3 iter 2 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check24 | 5.91 s | 1.807×, 2.435× | 1.048×, 1.060× | 1.097×, 1.198× |
| track 2 check23 (frame 30) | 6.26 s | 1.725×, 2.298× | 1 | 1.047×, 1.131× |
| track 3 iter 2 (frame 32) | 7.08 s | 1.648×, 2.032× | 0.955×, 0.884× | 1 |
| track 1 blk (frame 31) | 7.84 s | 1.389×, 1.835× | 0.805×, 0.798× | 0.843×, 0.903× |
| track 4 | 14.38 s | 1 | — | — |

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs check22 (geomean, total) | vs track 1 blk (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check24 | 2.74 s | 0.926×, 1.034× | 1.095×, 1.095× | 1.022×, 0.997× |
| track 1 blk (frame 31) | 2.73 s | 0.906×, 1.038× | 1.072×, 1.099× | 1 |
| track 2 check22 (frame 26) | 3.00 s | 0.846×, 0.945× | 1 | — |
| track 4 | 2.83 s | 1 | — | — |

From cycle counts, the track 2 lead had estimated 1.054× by geomean and 1.060× by total over check23 (dense), and 1.122× and 1.109× over check22 (sparse). The measured values are 1.048× and 1.060× (dense), and 1.095× and 1.095× (sparse). On dense, check24 extends track 2's lead: 1.097× over track 3 iteration 2 and 1.301× over track 1 blk by geomean. On sparse, check24 and blk are level: check24 leads by 1.022× by geomean, and blk leads by 1.003× by total. Remember that the two use different trusted I/O.

**Host load. The dense ratios are about 0.5% low, the frame 29–30 pattern.**
- **First dense attempt:** kept as [runs/frame33-dense-busy](runs/frame33-dense-busy). CPU 32 was 0% busy before and 91% after, and the load average went from 78 to 112. The carried-over ratios came out 0.6–1.7% low: check23 1.707× against 1.736× in frame 32, iteration 2 1.644× (1.653×), blk 1.384× (1.395×). Track 4's total was 14.39 s. Check24 against check23 was 1.046× by geomean and 1.059× by total, close to the second attempt.
- **Second dense attempt:** I started it after the load average fell below 70. CPU 56 was 0% busy at selection, 22% by the runner's before sample, and 6% after. The load average went from 67 to 103. The carried-over ratios are still 0.3–0.6% low: check23 1.725×, iteration 2 1.648× and blk 1.389×. Track 4's total is 14.38 s, against 13.91 s in frame 32.
- **Sparse:** CPU 44 was 1% busy before and 17% after, and the load average went from 59 to 66. The carried-over ratios hold: check22 0.846× (0.845× in frame 31) and blk 0.906× (0.906×). Track 4's total is 2.83 s.

### Frame 34 (dense): track 3 iterations 3 and 4, `t3_isautom` and `t3_refa`

Track 3's iteration 4 is from opt/track3 @ 256b5332, with the TRUST row in 820686ed, an ancestor. It includes iteration 3, `t3_isautom` as hand-written assembly with a Kraken proof. Iteration 4 adds `t3_refa`, refine's new dispatch target: it grows `naugraph.c`'s blocks and then jumps to `t3_refine`, which removes refine's first-call fallback. Sparse frame 34 is identical to frame 33.
- **ELF:** `f4c0817b002111a808e931e002f34a7bf325b858c1c345d6084ceff3119c0f3b`. It matches `experiments/verified-opt/track3/receipt.json` at 256b5332 and at 820686ed. I copied it from `.lake/verified-opt/track3/frames/f4c0817b/dense` and checked the hash of the copy.
- **Audit:** in `~/track3-scratch/logs/check_trust4.log`:
  - line 125142: `Track3.dense_elf_correct` depends only on [propext, Classical.choice, Quot.sound];
  - line 125151: the trust check passed on 38398 constants;
  - lines 125154–125156: the built ELF's hash (`f4c0817b…`), then "track 3 dense trust check passed" and "EXIT 0".

**Run.** [runs/frame34-dense](runs/frame34-dense) has 5 entrants and 10 rounds. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 3 iter 2 (geomean, total) | vs track 2 check24 (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check24 (frame 33) | 5.71 s | 1.811×, 2.441× | 1.096×, 1.199× | 1 |
| track 3 iter 4 | 6.61 s | 1.721×, 2.107× | 1.041×, 1.035× | 0.950×, 0.863× |
| track 3 iter 2 (frame 32) | 6.85 s | 1.652×, 2.036× | 1 | 0.912×, 0.834× |
| track 1 blk (frame 31) | 7.58 s | 1.392×, 1.839× | 0.842×, 0.903× | 0.769×, 0.754× |
| track 4 | 13.94 s | 1 | — | — |

From counts, the track 3 lead had estimated 1.031× and 1.032× for iteration 3 over iteration 2, and 1.006× and 1.016× for iteration 4 on top of that. Multiplied, that is about 1.037× and 1.049×. The measured gain of iteration 4 over iteration 2 is 1.041× by geomean and 1.035× by total. Track 3 iteration 4 beats track 1 blk by 1.236× by geomean and 1.146× by total. It trails track 2 check24 (0.950× by geomean, 0.863× by total).

**Host load.** Before the run I waited for the load average to fall from about 360 to below 80. CPU 81 was 3.9% busy at selection, 74% by the runner's before sample and 9% after. The load average went from 78 to 69. The carried-over ratios hold: iteration 2 is 1.652× (1.653× in frame 32) and blk is 1.392× (1.395×). Check24 is 1.811× (1.807× in frame 33, a run about 0.5% low). Track 4's total is 13.94 s, its quiet-host level.

### Frame 35 (dense and sparse): track 2 check25, block-shim I/O

Track 2's check25 is from opt/track2 @ e1564b9b, with docs (TRUST.md, SHA256SUMS) at 76fcc21d. It merges track 1's blk (block-shim I/O, frame 31) into track 2. It also adds the hybrid theorems `densenauty_track2_shim_calls_ok`, `densenauty_track2_reference_exists`, `Sparse.sparsenauty_track2_shim_calls_ok` and `Sparse.sparsenauty_track2_reference_exists`.
- **Trusted harness: track 2 now uses the block shim, the same as track 1 blk.** At e1564b9b the hashes are `io_stdio.c` `1df37ed2…`, `nv_sys.h` `84ad887f…`, `nv_io.c` `0601b013…` (verified) and `zalloc.c` `e7cb4571…`, identical to opt/track1 5a02aae0. From this frame, track 1 and track 2 share the same trusted I/O again. Frame 31 describes that shim, its exit statuses and the volatile-buffer assumption. Check24 (frame 33), included here as a baseline, still has the pre-blk byte shim.
- **ELFs:** dense `6ec76cbb50df5daa0b692114b8ff66d65282d5b60f7e2172e2f5a09a1e4af7ca`, sparse `a9fede90d41e068e2defd286c87c29696b0b1813f66115e1293a268c2a5b18a1`. Both match `experiments/hybrid/SHA256SUMS` at 76fcc21d, as do both `asm.json` files. I copied them to `.lake/verified-opt/track2-check25/` and checked the hashes of the copies.
- **Objects:** `cells.o`, `triv.o`, `sg.o` and `leaf.o` are byte-identical to check24's. Only the CompCert-compiled `dense.o` and `sparse.o` changed, which hold the C including the I/O and harness.
- **Audit:** in `.lake/t2-check25.log`:
  - lines 231401–231402: `sparsenauty_track2` and `densenauty_track2` depend only on [propext, Classical.choice, Quot.sound];
  - lines 305099–305124: the audited list of 26 theorems, all [propext, Classical.choice, Quot.sound]. It includes the hybrid `*_track2_shim_calls_ok` and `*_track2_reference_exists` (305116–305117, 305122–305123), and track 1's Statement `shim_calls_ok` and `reference_exists`;
  - line 305125: the trust check passed on 957896 constants;
  - lines 202353 and 202358: 77 (dense) and 96 (sparse) functions are aligned to 64 bytes.
- **Worktree:** opt-track2 was clean. The ELFs date from 21:15 and the log from 21:45.

**Run.** [runs/frame35-dense](runs/frame35-dense) (a re-run) has 5 entrants and 10 rounds, and [runs/frame35-sparse](runs/frame35-sparse) has 4 entrants and 8 rounds. Every output matched the expected output.

| Dense entrant | Total of medians | vs track 4 (geomean, total) | vs check24 (geomean, total) | vs track 1 blk (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check25 | 5.66 s | 1.857×, 2.472× | 1.019×, 1.013× | 1.326×, 1.345× |
| track 2 check24 (frame 33, byte shim) | 5.74 s | 1.823×, 2.440× | 1 | 1.302×, 1.328× |
| track 3 iter 4 (frame 34) | 6.65 s | 1.717×, 2.104× | 0.942×, 0.862× | 1.226×, 1.145× |
| track 1 blk (frame 31) | 7.62 s | 1.400×, 1.838× | 0.768×, 0.753× | 1 |
| track 4 | 14.00 s | 1 | — | — |

The dense table is from the re-run, [runs/frame35-dense](runs/frame35-dense). The original dense run is kept as [runs/frame35-dense-first](runs/frame35-dense-first), and the re-run reproduces it to within 0.01 on every ratio. The original had check25 at 1.848× and 2.466× against track 4, 1.019× and 1.012× against check24, and 1.326× against blk. See frame 36 for why it was re-run.

| Sparse entrant | Total of medians | vs track 4 (geomean, total) | vs check24 (geomean, total) | vs track 1 blk (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check25 | 2.40 s | 0.992×, 1.159× | 1.077×, 1.121× | 1.101×, 1.116× |
| track 2 check24 (frame 33, byte shim) | 2.69 s | 0.921×, 1.034× | 1 | 1.022×, 0.995× |
| track 1 blk (frame 31) | 2.68 s | 0.901×, 1.039× | 0.978×, 1.005× | 1 |
| track 4 | 2.78 s | 1 | — | — |

- **Block I/O on track 2:** like track 1 at frame 31, the verified block I/O is faster than the trusted byte shim, by 1.019× (dense) and 1.077× (sparse) by geomean.
- **Against the lead's estimates:** from cycle counts the lead had estimated 1.016 and 1.032 (dense) and 1.149 and 1.153 (sparse) against check24. Against blk the estimates were 1.357× (dense) and 1.133× (sparse). The measured values against blk are 1.326× and 1.101× by geomean.
- **Standings:** track 2 now leads on both sides. On sparse, check25 is level with track 4 by geomean (0.992×) and 1.159× faster by total.

**Host load.** Before the runs I waited about 30 minutes for the load average to fall from about 430 to below 80 (`.lake/verified-opt/wait-frame35-load.log`).
- **Sparse:** CPU 184 was 0% busy at selection, 86% by the runner's before sample and 8% after. The load average went from 68 to 58. The carried-over ratios are 0.005 low: check24 is 0.921× (0.926× in frame 33) and blk 0.901× (0.906×). The ratio between them, 0.978× by geomean, is the same as in frame 33.
- **Dense, original run:** CPU 113 was 0.5% busy before and 12% after, and the load average went from 52 to 89. Check24 was 1.813× (1.811× in frame 34) and blk 1.394× (1.392×). Track 3 iteration 4 was 1.712× (1.721×). Track 4's total was 14.27 s.
- **Dense re-run:** CPU 152 was 15% busy by the runner's before sample and 5% after, and the load average went from 77 to 66. Check24 is 1.823×, blk 1.400× and track 3 iteration 4 1.717×. Track 4's total is 14.00 s.


### Frame 36 (dense): track 3 iteration 5, a faster `t3_refine` partition

Track 3's iteration 5 (T1) is from opt/track3 @ 8456c588. It gives `t3_refine` a bottom-tested partition loop and faster `ptn` scans, on top of iteration 4. Sparse frame 36 is identical to frame 35, and the track 1 blk curve is drawn from frame 35's dense run.
- **ELF:** `8f340347897e2d475ea5514425d4d66208d31df003d1c18c486de579cf83e198`. It matches `experiments/verified-opt/track3/receipt.json` at 8456c588. I copied it from `.lake/verified-opt/track3/frames/8f340347/dense` and checked the hash of the copy.
- **Audit:** in `~/track3-scratch/logs/check_trust5.log`:
  - line 125392: `Track3.dense_elf_correct` depends only on [propext, Classical.choice, Quot.sound];
  - line 125401: the trust check passed on 38474 constants;
  - lines 125404–125406: the built ELF's hash (`8f340347…`), then "track 3 dense trust check passed" and "EXIT 0".
- **A `sorry` warning outside the theorem:** line 207 reads "declaration uses `sorry`" in `Kraken/X64/Examples/IncrementDMA.lean`, one of Kraken's own examples. It is outside the theorem's closure, as the axiom line shows (no `sorryAx`). The same warning is in the earlier track 3 logs: `check_trust1.log` line 207, `check_trust2.log` line 160 and `check_trust4.log` line 207.

**Run.** [runs/frame36-dense](runs/frame36-dense) has 4 entrants and 8 rounds; it is the second attempt. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 3 iter 4 (geomean, total) | vs track 2 check25 (geomean, total) |
|---|---:|---:|---:|---:|
| track 3 iter 5 | 5.81 s | 1.906×, 2.408× | 1.115×, 1.147× | 1.054×, 0.983× |
| track 2 check25 (frame 35) | 5.72 s | 1.808×, 2.449× | 1.058×, 1.166× | 1 |
| track 3 iter 4 (frame 34) | 6.66 s | 1.709×, 2.100× | 1 | 0.945×, 0.858× |
| track 4 | 14.00 s | 1 | — | — |

- **Against the lead's estimate:** from cycle counts, the track 3 lead had estimated 1.147 and 1.129 over iteration 4. The measured values are 1.115× by geomean and 1.147× by total.
- **Against track 2:** track 3 iteration 5 now leads track 2 check25 on dense by geomean (1.054×), but not by total (0.983×).

**Host load, and a discrepancy with frame 35.**
- **First attempt:** kept as [runs/frame36-dense-first](runs/frame36-dense-first). CPU 72 was 0.5% busy before and 6% after, and the load average went from 85 to 75. Check25 came out at 1.800× against track 4, against 1.848× in frame 35.
- **Second attempt:** CPU 72 was 0% busy before and 6% after, the load average went from 67 to 63, and track 4's total was 14.00 s. Check25 is 1.808×, and track 3 iteration 4 is 1.709× (1.721× in frame 34, 1.712× in frame 35).
- **The two attempts agree:** iteration 5 over iteration 4 is 1.115× and 1.147× in both.
- **The two frames disagree, and both reproduce.** Both attempts here put check25 at 1.800–1.808× against track 4, and at 1.057× against iteration 4. Frame 35 had 1.848× and 1.079×. The shift is broad across families, largest on bliss-ag and circulant-12, while iteration 4 moved only 0.5%. I re-ran frame 35 dense with the same entrants on a quiet host, and it reproduced frame 35: check25 1.857×, 1.081× against iteration 4. So neither run is an outlier. Check25's figure depends on which other entrants share the run: about 1.85× alongside check24, iteration 4 and blk (10 rounds), and about 1.80× alongside iterations 5 and 4 (8 rounds). Iteration 4 is stable at 1.709–1.717× in both sets. The cause is unknown. Within this frame, iteration 5 against check25 is 1.054× by geomean. With check25 at frame 35's level, the gap would be about 2.5% smaller.

### Frame 37 (dense): track 3 iteration 6 and track 2 check26

There are two new dense entrants, both proved. Sparse frame 37 is identical to frame 35. Because check25's ratio against track 4 depends on which entrants share a run (frames 35–36), every current dense leader is in this one run, and all comparisons below are taken within it.

**Track 3 iteration 6 (CT3)** is from opt/track3 @ f998ac27, with the receipt at 9db5228b, an ancestor. `t3_refine` now keeps each cell's end in `count[c+1]`, guarded on cell starts. Of the receipt's sources, only `t3.s` changed from iteration 5 (`734d5aa7…` to `2ec324b6…`).
- **ELF:** `ef354d36faaabc78967b85ee731303a1dc2f2975c1d4afeb551a7f31d695fb80`. It matches `experiments/verified-opt/track3/receipt.json` at f998ac27. I copied it from `.lake/verified-opt/track3/frames/ef354d36/dense` to `.lake/verified-opt/track3-iter6/dense` and checked the hash of the copy.
- **Audit:** in `~/track3-scratch/logs/check_trust6.log`:
  - line 125907: `Track3.dense_elf_correct` depends only on [propext, Classical.choice, Quot.sound];
  - line 125916: the trust check passed on 39110 constants;
  - lines 125917–125921: the ELF hash from the proof sources, the receipt and the built ELF (all `ef354d36…`), then "track 3 dense trust check passed" and "EXIT 0".
- **The `sorry` warning outside the theorem:** line 207 is the same warning as in earlier track 3 logs, in Kraken's own `Kraken/X64/Examples/IncrementDMA.lean`. It is outside the theorem's closure, as the axiom line shows.
- **Worktree:** opt-track3 was clean, at 40ff6cc7, a descendant of f998ac27.

**Track 2 check26** is from opt/track2 @ 18eeac48, a merge of opt/track2-bc, where the artifact commit is 2bac2807. It replaces dense `bestcell_core` with Kraken-proved assembly (`bc.S`). It is the fourth replaced dense routine, and `densenauty_track2` gains a sixth conjunct. The C change since check25 is `c/opt/naugraph.c` (dispatch) and its `csyntax` JSON. The trusted harness is unchanged from check25 (the block shim: `io_stdio.c` `1df37ed2…`, `nv_sys.h` `84ad887f…`, `nv_io.c` `0601b013…`, `zalloc.c` `e7cb4571…` at both e1564b9b and 18eeac48).
- **ELF:** `75808a14cef8274869313e5ad8b73ef7be225037570a98944a435dce70bcd362`, and `asm.json` `e31b0aaa…`. Both match `experiments/hybrid/SHA256SUMS` at 2bac2807, which still lists check25's sparse ELF (`a9fede90…`), so sparse is unchanged. I copied `.lake/t2-check26/external/` from opt-track2-bc to `.lake/verified-opt/track2-check26/external/` and checked the hashes of the copies.
- **Objects:** `bc.o` (`2a63396b…`) and `bc.S` (`79376855…`) are new. `cells.o`, `triv.o` and `leaf.o` are byte-identical to check25's. `dense.o` changed (`e7f01f74…`).
- **Audit:** in opt-track2-bc's `.lake/t2-check26.log`:
  - lines 235705–235706: `sparsenauty_track2` and `densenauty_track2` depend only on [propext, Classical.choice, Quot.sound];
  - lines 309590–309615: the audited list of 26 theorems, all [propext, Classical.choice, Quot.sound], including the hybrid `*_track2_shim_calls_ok` and `*_track2_reference_exists` (309607–309608, 309613–309614);
  - line 309616: the trust check passed on 967198 constants, and the log ends "EXIT 0";
  - line 202544: 77 dense functions are aligned to 64 bytes.
  The log has no occurrence of `sorry`.
- **Worktree:** opt-track2-bc (branch opt/track2-bc, HEAD 18eeac48) has 41 uncommitted modified Lean files, last touched 00:56–00:59. That is after the ELFs (23:54) and the log (00:34), so they do not affect this artifact.

**Run.** [runs/frame37-dense](runs/frame37-dense) has 6 entrants and 12 rounds; it is the second attempt. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 3 iter 5 (geomean, total) | vs track 2 check26 (geomean, total) | vs track 2 check25 (geomean, total) |
|---|---:|---:|---:|---:|---:|
| track 3 iter 6 | 5.25 s | 2.118×, 2.736× | 1.104×, 1.133× | 1.117×, 1.073× | 1.148×, 1.113× |
| track 3 iter 5 (frame 36) | 5.95 s | 1.918×, 2.415× | 1 | 1.012×, 0.947× | 1.040×, 0.983× |
| track 2 check26 | 5.63 s | 1.896×, 2.549× | 0.988×, 1.056× | 1 | 1.028×, 1.037× |
| track 2 check25 (frame 35) | 5.85 s | 1.845×, 2.458× | 0.962×, 1.018× | 0.973×, 0.964× | 1 |
| track 1 blk (frame 31) | 7.86 s | 1.391×, 1.828× | 0.725×, 0.757× | 0.734×, 0.717× | 0.754×, 0.744× |
| track 4 | 14.37 s | 1 | — | — | — |

- **Against the leads' estimates:** from cycle counts, the track 3 lead had estimated 1.133 and 1.120 for iteration 6 over iteration 5. The measured values are 1.104× by geomean and 1.133× by total. The track 2 lead had estimated 1.039 and 1.030 for check26 over check25, and the measured values are 1.028× and 1.037×.
- **Standings:** track 3 iteration 6 leads on dense by both measures. It beats check26 by 1.117× by geomean and 1.073× by total, the first time a track 3 entrant has led track 2 by total. Check26 and iteration 5 are level: iteration 5 leads by 1.012× by geomean, and check26 leads by 1.056× by total. Against track 1 blk, iteration 6 is 1.523× by geomean.

**Host load, and the carried-over ratios.**
- **First attempt:** kept as [runs/frame37-dense-first](runs/frame37-dense-first). Before it I waited about 45 minutes for the load average to fall from about 200 (`.lake/verified-opt/wait-frame37-load.log`). CPU 44 was 0.5% busy before and 17% after, the load average went from 75 to 80, and track 4's total was 14.27 s. The carried-over ratios moved by 0.008–0.009: iteration 5 was 1.914× against track 4 (1.906× in frame 36), and blk 1.391× (1.400× in frame 35). That is outside the usual 0.005 tolerance, so I re-ran with the same entrants.
- **Second attempt:** CPU 128 was 6% busy before and 4% after, the load average stayed at 85, and track 4's total was 14.37 s. It reproduces the first attempt to within 0.006 on every ratio: iteration 6 against iteration 5 is 1.104× (1.108×), and check26 against check25 is 1.028× (1.027×). It also reproduces the shifts in the carried-over ratios (iteration 5 1.918×, blk 1.391×). So, as in frames 35–36, they look like an effect of the lineup, not of load.
- **check25 against track 4** is 1.840× and 1.845× here, between its frame-36 setting (1.80×) and its frame-35 setting (1.85×). All comparisons in the table are within one run, so they don't depend on this.

### Frame 38 (sparse): track 2 check27a; track 4's sparse ELF is now proved

There is one new sparse entrant, track 2 check27a, run in one lineup with every sparse leader. Dense frame 38 is identical to frame 37.

**Track 4 sparse is now proved.** `Track4.Final.sparse_elf_correct` covers the sparse ELF `867f7cd0d0fe08fe3f8322e8a93811d0bee94fec27d85ade2842ff2031e78875`. This is the same file, byte for byte (`cmp`), as the sparse track 4 baseline used since frame 0 (`.lake/verified-opt/track4/sparse`), so the earlier sparse track 4 curves already show the proved binary. The record is in opt-track4's `experiments/verified-opt/track4/TRUST.md` at f48b9d9d:
- `TRACK4_SPARSE_FINAL=1 check_trust.sh` was run in a fresh clone of opt/track4 and exited 0. It was resumed at b9f6e8e3 after an external SIGTERM; that commit differs from 5e21c709 only in `kraken/setup.sh`.
- Every end-to-end and component theorem uses [propext, Classical.choice, Quot.sound] (`sparse_load` uses propext and Quot.sound only).
- The trust check passed on 58751 constants.
- `sparseElf` equals receipt `elf_sha256.sparse`, which is `867f7cd0…`.

The coordinator also reports that main checked the clean-clone run. On sparse, track 4's curve is now drawn as proved; dense track 4 stays "proof pending".

**Track 2 check27a** is from opt/track2-sg @ 0030fc9f (docs), with the code at 9a6980cd. It replaces sparse `bestcell_sg_core` with Kraken-proved assembly (`bs.S`). It is the third replaced sparse routine, and `sparsenauty_track2` gains a fifth conjunct. The pipeline also drops the uncalled `bestcell_sg_count`. The branch merges check26 (3b546505). The C change since check25 is `c/opt/nausparse.c` and its `csyntax` JSON for sparse, plus check26's `c/opt/naugraph.c` on dense. The trusted harness is unchanged (`io_stdio.c` `1df37ed2…`, `nv_sys.h` `84ad887f…`, `nv_io.c` `0601b013…`, `zalloc.c` `e7cb4571…`).
- **ELF:** `1297f23964f4f2b29992b8c37c61c1345d52da35f87a53d02254e7c44c59d7ba`, and `asm.json` `885df3a2…`. Both match `experiments/hybrid/SHA256SUMS` at 0030fc9f. I copied `.lake/t2-check27a/sparse-external/` to `.lake/verified-opt/track2-check27a/sparse-external/` and checked the hashes of the copies.
- **Objects:** `bs.S` (`46b27c8b…`) and `bs.o` (`0abb9d4a…`) are new. `sg.S`, `sg.o`, `leaf.S` and `leaf.o` are byte-identical to check25's. `sparse.o` changed (`e03f753b…`).
- **Audit:** in opt-track2-sg's `.lake/t2-check27a.log`:
  - lines 239442–239443: `sparsenauty_track2` and `densenauty_track2` depend only on [propext, Classical.choice, Quot.sound];
  - lines 313314–313339: the audited list of 26 theorems, all [propext, Classical.choice, Quot.sound]. The sparse hybrid theorems (`sparsenauty_track2`, `_correct`, `_shim_calls_ok`, `_reference_exists` and `leaf_bridge`) are at 313335–313339;
  - line 313340: the trust check passed on 971603 constants;
  - line 313346: the ELF hash `1297f239…`;
  - line 313358: "EXIT 0";
  - line 202539: 95 sparse functions are aligned to 64 bytes.
  The log has no occurrence of `sorry`.
- **Worktree:** opt-track2-sg was clean. The ELFs date from 01:03 and the log from 01:48.

**Run.** [runs/frame38-sparse](runs/frame38-sparse) has 4 entrants and 8 rounds; it is the second attempt. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 2 check25 (geomean, total) | vs track 1 blk (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check27a | 2.31 s | 1.013×, 1.204× | 1.025×, 1.041× | 1.127×, 1.162× |
| track 2 check25 (frame 35) | 2.41 s | 0.989×, 1.156× | 1 | 1.100×, 1.116× |
| track 1 blk (frame 31) | 2.69 s | 0.899×, 1.036× | 0.909×, 0.896× | 1 |
| track 4 (now proved) | 2.79 s | 1 | — | — |

- **Standings:** check27a extends track 2's sparse lead, to 1.127× over track 1 blk by geomean. It is the first sparse entrant faster than track 4 by geomean (1.013×).
- **Drawing:** from this frame, sparse track 4 is drawn as proved, in the same grey.

**Host load.**
- **First attempt:** kept as [runs/frame38-sparse-busy](runs/frame38-sparse-busy). After a wait for the load average to fall below 80, CPU 7 was 0% busy before and 10% after, and the load average went from 76 to 78. Every absolute time was about 10% up, and track 4's total was 3.01 s. The carried-over ratios came out 1.5–2.2% low: check25 0.970× and blk 0.886× against track 4, compared with 0.992× and 0.901× in frame 35. Check27a against check25 was 1.021× and 1.034× there.
- **Second attempt:** I started it after the load average fell below 60, which took an hour (`.lake/verified-opt/wait-frame38-load2.log`). CPU 33 was 14% busy by the runner's before sample and 3% after, and the load average went from 53 to 54. Track 4's total is 2.79 s. The carried-over ratios are within 0.003 of frame 35: check25 0.989×, blk 0.899×, and check25 against blk 1.100× (1.101×).

### Frame 39 (sparse): track 3 sparse iteration 0

This is track 3's first sparse entrant. Dense frame 39 is identical to frame 37. Track 3's sparse iteration 0 is from opt/track3 @ 42459cd7. It is track 4's sparse ELF with the unreachable code freed (schreier, naurng, at 0x40d730), and `Track3.sparse_elf_correct` is proved for it. The next commit, 65f7f9a1, changes only `ARCHITECTURE.md` and `TRUST.md`. The start rule expected about 1.000× against track 4.
- **ELF:** `d00cf1f9372d142445fcbd96f7259b5710913ff858d24d17fcd352b4cebb0907`. It matches `experiments/verified-opt/track3/receipt.json` at 42459cd7. I copied it from `.lake/verified-opt/track3/frames/d00cf1f9/sparse` to `.lake/verified-opt/track3-s0/sparse` and checked the hash of the copy.
- **Audit:** in `~/track3-scratch/logs/check_trust_s0.log`:
  - line 218087: `Track3.sparse_elf_correct` depends only on [propext, Classical.choice, Quot.sound];
  - line 218105: the trust check passed on 65675 constants;
  - lines 218106–218109: the ELF hash from the proof sources, the receipt and the built ELF (all `d00cf1f9…`), then "track 3 sparse trust check passed";
  - line 218111: "EXIT 0".
  Line 207 is the known `sorry` warning in Kraken's own `IncrementDMA.lean` example, outside the theorem.
- **Worktree:** opt-track3 was clean, at 65f7f9a1.

**Run.** [runs/frame39-sparse](runs/frame39-sparse) has 4 entrants and 8 rounds; it is the second attempt. Every output matched the expected output.

| Entrant | Total of medians | vs track 4 (geomean, total) | vs track 3 s0 (geomean, total) | vs track 1 blk (geomean, total) |
|---|---:|---:|---:|---:|
| track 2 check27a (frame 38) | 2.32 s | 1.012×, 1.205× | 1.012×, 1.205× | 1.126×, 1.163× |
| track 3 sparse iter 0 | 2.79 s | **1.000×, 1.000×** | 1 | 1.113×, 0.966× |
| track 1 blk (frame 31) | 2.70 s | 0.898×, 1.036× | 0.898×, 1.036× | 1 |
| track 4 (proved) | 2.79 s | 1 | 1.000×, 1.000× | 0.898×, 1.036× |

Track 3's sparse iteration 0 matches track 4 exactly (1.000× by geomean and by total; 1.001× and 0.999× in the first attempt), as the start rule expected. Freeing the dead code costs nothing and gains nothing.
In the figure, its curve lies under track 4's.

**Host load.**
- **First attempt:** kept as [runs/frame39-sparse-first](runs/frame39-sparse-first). CPU 0 was 0.5% busy before and 1% after, the load average went from 52 to 65, and track 4's total was 2.80 s. Track 3 against track 4 was 1.001× and 0.999×. The carried-over ratios came out 0.008–0.009 low: check27a 1.004× and blk 0.891× against track 4, compared with 1.013× and 0.899× in frame 38. Check27a against blk was 1.126×, as in frame 38. So I re-ran after the load fell below 60.
- **Second attempt:** CPU 6 was 3% busy before and 5% after, the load average went from 68 to 72, and track 4's total was 2.79 s. The carried-over ratios are within 0.001 of frame 38: check27a 1.012× and blk 0.898×.

### Frame 40 (dense and sparse): track 1 under gcc, run under load

**Run under load.** The load average stayed above 80 from about 05:00 to 11:00 UTC, peaking at about 500. Under the coordinator's fallback, I ran both sides at 11:00 on the quietest CPU with 28 rounds, twice the usual. Compare entrants only within this frame. I also recorded user-mode cycles, which the load affects much less.

**Trust change for track 1.** By the user's ruling, track 1's C is proved via CompCert4Lean's C semantics, with the refinement and Lean proofs (`Statement.*_source_*`), and **gcc is trusted at runtime**. Track 1's entrant is therefore its gcc build, drawn solid in track 1's colour. The CompCert-compiled blk stays as a lighter secondary curve. The gcc flags belong to the track 1 lead: `-O4 -mpopcnt -funroll-loops -fwrapv -fwrapv-pointer -fno-strict-aliasing -ffp-contract=off` (G0 has no `-funroll-loops`), with the shim at `-O2` and the link `-no-pie`. Note that track 1's gcc builds and blk are dynamically linked against glibc, as are track 2's ELFs up to check28 (corrected in frame 43; this line first said track 2 was static). Track 4 and track 3 are static.

**Entrants.** The full provenance is in `entrants-frame40.json` and in BENCH-HANDOFF.md, "Frame 40". Every ELF's hash was checked against what the coordinator gave.
- **Track 1:**
  - p2h (dense, `ba7a2a2c…`): opt/track1 34476895, `trustB.log` 36436 constants, EXIT 0;
  - unr (sparse, `be981fec…`): a0b7bc00, `trust-all.log` 36427 constants;
  - G0 (`f39db43c…` / `c1938f06…`): 558da227, 900491 constants.
- **Track 2:** check27 (dense, `5cd45c57…`, opt/track2 20c295d5, 973389 constants); check27a (sparse, frame 38).
- **Track 3:** sparse iteration 2 (`350e707b…`, 0cdadc94, 68300 constants) and iteration 0 (frame 39); dense iteration 6 (frame 37).
- **Interim gcc build:** an informational build by the bench agent, drawn dashed on dense. It is blk's C compiled with track 4's flags plus `-fwrapv -fno-strict-aliasing`, linked like track 4 (static, `-nostdlib`, through `track1-gcc/freestanding_blk.c`) by `experiments/verified-opt/track1-gcc/build.sh`. All 149 outputs per side matched the manifest.

**Runs.** [runs/frame40-dense](runs/frame40-dense) and [runs/frame40-sparse](runs/frame40-sparse) each have 7 entrants and 28 rounds. Every output matched the expected output. The cycle columns are user-mode cycles from `ucount`, the minimum of 3 runs on CPU 10 at a load average of 110–210 (`runs/frame40-*/cycles.json`; driver `track1-gcc/cycles.py` with ucount.c from opt/track1 counters).

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) | Wall vs track 1 CompCert blk |
|---|---:|---:|---:|---:|
| track 3 iter 6 | 5.35 s | 2.110×, 2.730× | 2.271×, 2.813× | 1.520×, 1.486× |
| track 2 check27 | 5.44 s | 1.969×, 2.686× | 2.206×, 2.806× | 1.419×, 1.462× |
| **track 1 (gcc runtime) p2h** | 5.53 s | **1.890×, 2.642×** | 2.110×, 2.759× | **1.362×, 1.438×** |
| interim gcc build, static link | 7.17 s | 1.588×, 2.039× | 1.651×, 2.076× | 1.144×, 1.110× |
| track 1 (gcc runtime) G0 | 7.44 s | 1.454×, 1.964× | 1.554×, 2.017× | 1.047×, 1.069× |
| track 1 (CompCert) blk | 7.95 s | 1.388×, 1.837× | 1.473×, 1.885× | 1 |
| track 4 | 14.61 s | 1 | 1 | — |

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) | Wall vs track 1 CompCert blk |
|---|---:|---:|---:|---:|
| track 3 sparse iter 2 | 2.42 s | 1.142×, 1.261× | 1.177×, 1.297× | 1.284×, 1.233× |
| **track 1 (gcc runtime) unr** | 2.45 s | **1.015×, 1.247×** | 1.174×, 1.361× | **1.142×, 1.220×** |
| track 2 check27a | 2.53 s | 1.003×, 1.208× | 1.138×, 1.281× | 1.127×, 1.182× |
| track 1 (gcc runtime) G0 | 2.55 s | 0.997×, 1.197× | 1.144×, 1.273× | 1.121×, 1.171× |
| track 3 sparse iter 0 | 3.07 s | 1.001×, 0.994× | 1.001×, 1.001× | 1.126×, 0.973× |
| track 1 (CompCert) blk | 2.99 s | 0.889×, 1.022× | 0.965×, 1.077× | 1 |
| track 4 (proved) | 3.05 s | 1 | 1 | — |

- **The question:** yes, track 1's C under gcc beats track 4, which is gcc on nauty's original C. Dense p2h is 1.890× faster by geomean and 2.642× by total. Sparse unr is 1.015× by geomean and 1.247× by total. Against the CompCert-compiled blk, gcc gains 1.362× (dense) and 1.142× (sparse) by geomean.
- **Startup cost of dynamic linking:** the gap between wall time and cycles is widest for the dynamically linked builds. On sparse, unr is 1.015× by wall time but 1.174× by cycles. User-mode cycles leave out the kernel's share of process startup, which the glibc-linked builds pay more of on these short instances. The interim build, linked like track 4, is 1.092× faster than G0 by wall-time geomean on dense (1.588× against 1.454×), with similar flags. So a static, freestanding link is worth testing for track 1.
- **Standings:** track 3 leads on both sides by geomean. On sparse, track 1 unr is level with track 3's iteration 2 by total (1.247× against 1.261×).

**Host load.**
- **Dense:** CPU 10 was 0% busy before and 22% after, and the load average went from 131 to 110. Track 4's total was 14.61 s, against about 13.96 s when quiet. The carried-over ratios held: blk 1.388× (1.391× in frame 37) and iteration 6 2.110× (2.118×).
- **Sparse:** CPU 119 was 4% busy before and 56% after, and the load average went from 107 to 571. Track 4's total was 3.05 s, against 2.79 s. The carried-over ratios are about 1% low: blk 0.889× (0.898× in frame 39), check27a 1.003× (1.012×), and s0 1.001× (1.000×).

### Frame 41 (dense and sparse): track 1 G1 (static link) and track 3 dense iteration 7, run under load

**Run under load.** The coordinator asked for a quiet 14-round re-run of frame 40 (load below 80 for dense, below 60 for sparse). The load average dipped to 74 at 12:21 UTC and a first dense attempt started then, but the load went back to 110–230 within minutes and stayed above 100 for the next hour. Under the fallback, both sides were run at twice the usual rounds, and user-mode cycles were recorded as well. Compare entrants only within this frame. Rounds must be a multiple of the entrant count, so the base was 18 dense (9 entrants) and 16 sparse (8 entrants), not 14; the runs used 36 and 32.

**Track 4 is proved on both sides.** Dense track 4 is now proved end to end: `Track4.Final.dense_elf_correct: [propext, Classical.choice, Quot.sound]` (`~/track3-scratch/logs/check_trust7.log` line 125967). From this frame its curve is drawn as proved, not "proof pending". Sparse track 4 has been proved since frame 38.

**Track 1 link change.** Track 1's primary entrant is now **G1** (branch opt/track1-g1 38e4a8fd): the same gcc-runtime C and flags as p2h/unr (`-O4 -mpopcnt -funroll-loops -fwrapv -fwrapv-pointer -fno-strict-aliasing -ffp-contract=off`, shim `-O2`), but linked **static and freestanding, like track 4** (`start.S`, `nv_rt.c`, c709b863). The dynamically linked p2h (dense) and unr (sparse) stay as lighter secondary curves. The trust ruling is unchanged from frame 40: the C is proved via CompCert4Lean's C semantics, and gcc is trusted at runtime.

**Entrants.** The provenance is in `entrants-frame41.json`. These are frame 40's entrants plus:
- **Track 1 G1:** dense `9be4336be1fe2d7e02a0cc4e1185faf577b1482f21b7f9305800315c15ca7de2`, sparse `c4cc123ec22a1cde4000ed7b484e112297aa6e89f70330e486d33a7864f485a1`, from opt-track1-tly `.lake/guard-g1/static/`. They were built at c709b863 (runtime and guard; branch head 38e4a8fd). The guard log is opt-track1-tly `.lake/g1/guard-g1.log`, which ends EXIT 0 (line 36), and the receipt is `.lake/guard-g1/receipt.json` (`6fdf7818…`). G1 has no trust check of its own because its Lean side is unchanged from p2h; p2h's `.lake/l6/trustB.log` reads "trust check passed: 36436 constants, axioms [propext, Quot.sound, Classical.choice]" (line 70991), EXIT 0 (line 70993). The coordinator verified the ELFs, and the bench agent checked the hashes of the source and the copy (`.lake/verified-opt/track1-g1/`).
- **Track 3 dense iteration 7:** `a105feec006a362f615ce7f33c05ae81a2a5d7993942e189efb0a62e3ee72db5`, opt/track3 43f0ec5b. In `t3_refine`, the count loop keeps only bmin/bmax (cmov), in separate pair and window loops. The bucket is zeroed and tallied only for a cell that splits; `seg_ncCount` is re-proved. Of the receipt's sources, only `t3.s` changed (`2ec324b6…` to `be05fd76…`). `Track3.dense_elf_correct: [propext, Classical.choice, Quot.sound]`, "trust check passed: 39183 constants", denseElf, receipt and built ELF all `a105feec…`, EXIT 0 (`~/track3-scratch/logs/check_trust7.log` lines 125966, 125975–125981; line 7 has the usual Kraken `IncrementDMA.lean` sorry warning, outside the theorem's closure). The copy is from opt-track3 `.lake/verified-opt/track3/frames/a105feec/dense`.

**Runs.** [runs/frame41-dense](runs/frame41-dense) has 9 entrants and 36 rounds; [runs/frame41-sparse](runs/frame41-sparse) has 8 entrants and 32 rounds. [runs/frame41-dense-first](runs/frame41-dense-first) is the 18-round first attempt. Every output matched the expected output. The cycle columns are user-mode cycles from `ucount`, the minimum of 3 runs on CPU 85 at a load average of 120–126 (`runs/frame41-*/cycles.json`).

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) | Wall vs track 1 CompCert blk |
|---|---:|---:|---:|---:|
| **track 3 iter 7** | 5.32 s | **2.204×, 2.846×** | 2.386×, 2.943× | 1.594×, 1.560× |
| track 3 iter 6 | 5.57 s | 2.105×, 2.718× | 2.265×, 2.801× | 1.522×, 1.491× |
| **track 1 (gcc runtime) G1, static** | 5.71 s | **1.991×, 2.649×** | 2.123×, 2.737× | 1.440×, 1.453× |
| track 2 check27 | 5.68 s | 1.956×, 2.663× | 2.201×, 2.797× | 1.414×, 1.460× |
| track 1 (gcc runtime) p2h, dynamic | 5.78 s | 1.878×, 2.618× | 2.102×, 2.744× | 1.358×, 1.436× |
| interim gcc build, static link | 7.45 s | 1.587×, 2.030× | 1.653×, 2.079× | 1.148×, 1.113× |
| track 1 (gcc runtime) G0 | 7.75 s | 1.450×, 1.951× | 1.553×, 2.018× | 1.048×, 1.070× |
| track 1 (CompCert) blk | 8.30 s | 1.383×, 1.824× | 1.470×, 1.883× | 1 |
| track 4 (proved) | 15.13 s | 1 | 1 | — |

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) | Wall vs track 1 CompCert blk |
|---|---:|---:|---:|---:|
| **track 1 (gcc runtime) G1, static** | 2.26 s | **1.145×, 1.294×** | 1.216×, 1.362× | 1.294×, 1.256× |
| track 3 sparse iter 2 | 2.32 s | 1.142×, 1.255× | 1.175×, 1.292× | 1.291×, 1.218× |
| track 1 (gcc runtime) unr, dynamic | 2.34 s | 1.007×, 1.250× | 1.170×, 1.361× | 1.138×, 1.213× |
| track 3 sparse iter 0 | 2.92 s | 1.000×, 0.999× | 1.000×, 1.000× | 1.130×, 0.969× |
| track 2 check27a | 2.45 s | 0.993×, 1.191× | 1.134×, 1.275× | 1.122×, 1.156× |
| track 1 (gcc runtime) G0 | 2.46 s | 0.989×, 1.185× | 1.138×, 1.268× | 1.118×, 1.150× |
| track 1 (CompCert) blk | 2.83 s | 0.884×, 1.030× | 0.965×, 1.075× | 1 |
| track 4 (proved) | 2.92 s | 1 | 1 | — |

- **Track 3 iteration 7:** 1.047× faster than iteration 6 by both geomean and total (1.044×, 1.047× in the first attempt). Against check27 it is 1.127× and 1.069×. Track 3 still leads dense.
- **Track 1 G1:** the static link is worth 1.060× by geomean against p2h on dense, but only 1.012× by total. On sparse it is worth 1.137× and 1.035× against unr. The gain is largest on short instances, where process startup matters. The gap between wall-time and cycle ratios mostly closes (sparse G1 1.145× by wall time against 1.216× by cycles; unr 1.007× against 1.170×). On sparse, G1 is level with track 3 iteration 2 by geomean (1.002×) and ahead by total (1.031×). On dense, G1 passes check27 by geomean (1.018×) and is level by total (0.995×).
- **Drawn curves:** G0 and the interim build are in the runs but are no longer drawn.

**Host load.**
- **Dense:** CPU 70 was 4% busy before and 2% after, and the load average went from 121 to 114. Track 4's total was 15.13 s, against about 13.96 s when quiet. The carried-over ratios against frame 40 (also under load) moved by 0.012 at most: p2h 1.878× (1.890×), check27 1.956× (1.969×), iter 6 2.105× (2.110×), blk 1.383× (1.388×). In the first attempt (CPU 165, 0% before and 99% after, load 74 to 142, track 4 15.50 s), every ratio is within 0.007 of the final run's.
- **Sparse:** CPU 19 was 1% busy before and 8% after, and the load average went from 102 to 108. Track 4's total was 2.92 s, against 2.79 s. Carried over: s2 1.142× (1.142× in frame 40), unr 1.007× (1.015×), check27a 0.993× (1.003×), blk 0.884× (0.889×), s0 1.000×.

### Frame 42 (dense and sparse): track 2 check28 and track 3 sparse iteration 3

**Load.** Dense ran at the asked-for 14 rounds, started at a load average of 76 (below 80). Sparse is **run under load**: the load stayed at 135–175 for 30 minutes against a target below 60, so under the coordinator's fallback it ran at 28 rounds, and user-mode cycles were recorded for both sides. Compare entrants only within this frame.

**Entrants.** The provenance is in `entrants-frame42.json`. Since frame 41, G0, the interim gcc build, track 3 dense iteration 6 and sparse iteration 0 have been dropped (not drawn, or superseded), which leaves 7 entrants per side, so 14 rounds is a valid count.
- **Track 2 check28 (dense):** `0dafe4ff6dd99046869231076224c9c124415dfc3e782d30b65952987b49199d`, which adds refine_core in asm (`RefineCoreOk` from `refineCore_satisfies`). It is commit 482d0501 on opt/track2-int, merged into opt/track2 as 23686a9c, and the ELF comes from opt-track2 `.lake/t2-check28/external/dense-hybrid`. Its log is opt-track2-int `.lake/t2-check28.log`:
  - line 267136: `'NautyVerified.Hybrid.densenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 341388: "trust check passed: 981622 constants";
  - line 341408: EXIT 0.

  The build directory's SHA256SUMS lists `0dafe4ff…`, and so does the committed `experiments/hybrid/SHA256SUMS` from opt/track2 4601aeef, the commit after the merge, which also adds the TRUST artifact lines. 482d0501 and 23686a9c still list check27 (`5cd45c57…`). Track 2 sparse stays check27a.
- **Track 3 sparse iteration 3:** `699e780fda8f93d39642a90c90e36a7b4eac89d46ba15ccdfff247fa2b3ddcf9`, which replaces the I/O calls in `main`/`emit_generator` with verified `t3s_nv_read`/`t3s_nv_write` leaves (opt/track3 646b5169, merging t3/io; receipt 68886d03). Its log is `~/track3-scratch/logs/check_trust_s3.log`:
  - line 223516: `Track3.sparse_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 223534: "trust check passed: 69032 constants";
  - line 223540: EXIT 0.

The coordinator verified both artifacts. The bench agent checked the hashes of the source and the copy.

**Runs.** [runs/frame42-dense](runs/frame42-dense) has 7 entrants and 14 rounds; [runs/frame42-sparse](runs/frame42-sparse) has 7 entrants and 28 rounds. Every output matched the expected output. The cycles are from `ucount`, the minimum of 3 runs on CPU 84 at a load average of 84–108 (`runs/frame42-*/cycles.json`).

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| track 3 iter 7 | 5.01 s | 2.211×, 2.851× | 2.380×, 2.946× |
| **track 2 check28** | 5.18 s | **2.007×, 2.755×** | 2.260×, 2.901× |
| track 1 (gcc runtime) G1, static | 5.38 s | 1.997×, 2.656× | 2.126×, 2.752× |
| track 2 check27 | 5.35 s | 1.969×, 2.672× | 2.206×, 2.808× |
| track 1 (gcc runtime) p2h, dynamic | 5.45 s | 1.890×, 2.623× | 2.108×, 2.757× |
| track 1 (CompCert) blk | 7.81 s | 1.388×, 1.828× | 1.471×, 1.884× |
| track 4 (proved) | 14.28 s | 1 | 1 |

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 sparse iter 3** | 2.27 s | **1.167×, 1.293×** | 1.221×, 1.347× |
| track 1 (gcc runtime) G1, static | 2.26 s | 1.146×, 1.295× | 1.213×, 1.362× |
| track 3 sparse iter 2 | 2.33 s | 1.145×, 1.257× | 1.180×, 1.298× |
| track 1 (gcc runtime) unr, dynamic | 2.34 s | 1.011×, 1.256× | 1.170×, 1.361× |
| track 2 check27a | 2.45 s | 0.995×, 1.195× | 1.135×, 1.281× |
| track 1 (CompCert) blk | 2.85 s | 0.886×, 1.030× | 0.962×, 1.077× |
| track 4 (proved) | 2.93 s | 1 | 1 |

- **Check28:** 1.019× faster than check27 by geomean and 1.031× by total. It moves track 2 past G1 by geomean (2.007× against 1.997×) and by total. Track 3 iteration 7 still leads dense; check28 is 0.908× and 0.967× against it.
- **Sparse iteration 3:** 1.019× faster than iteration 2 by geomean and 1.029× by total. It takes the sparse lead by geomean, 1.018× ahead of G1, and is level with G1 by total (0.999×).

**Host load.**
- **Dense:** CPU 40 was 8% busy before and 64% after, and the load average went from 76 to 98. Track 4's total was 14.28 s, against about 13.96 s when quiet. The carried-over ratios against frame 41 (36 rounds, under load): p2h 1.890× (1.878×), check27 1.969× (1.956×), iter 7 2.211× (2.204×), G1 1.997× (1.991×), blk 1.388× (1.383×).
- **Sparse:** CPU 92 was 6% busy before and 7% after, and the load average went from 145 to 112. Track 4's total was 2.93 s, against about 2.79 s when quiet. Carried over: G1 1.146× (1.145× in frame 41), s2 1.145× (1.142×), unr 1.011× (1.007×), check27a 0.995× (0.993×), blk 0.886× (0.884×).

### Frame 43 (dense and sparse): track 2 check29a, static link

**Both sides ran at 14 rounds, near quiet.** Track 4's totals were 13.95 s dense and 2.80 s sparse, which is quiet-host level. Neither side needed the under-load fallback.

**Track 2 link change.** Check29a is check28's dense objects and check27a's sparse objects, relinked **static and freestanding on track 1's G1 runtime** (E4 in track 2's TRUST.md: `start.S`, `nv_rt.c`, `nv_sys.h` in place of glibc and `io_stdio.c`). Tracks 1 (G1), 2, 3 and 4 are now all static. **Correction:** track 2's ELFs up to check28 were dynamically linked over glibc. Frame 40's section said track 2 was static, and that line is now corrected.

**Entrants.** The provenance is in `entrants-frame43.json`. Check27 (dense) and track 3 sparse iteration 2 were dropped, leaving 7 per side. Check28 and check27a stay as lighter secondary curves. Track 3 sparse iteration 4 was not yet verified when the sparse run started, so it is not here.
- **Track 2 check29a:**
  - dense `34daf98b20a8d32116a551491f2b1eae23c1a228620264d63029a2d8d7a6e8b9`;
  - sparse `124df8584c4819f8ea94f6ebea6cf54df6e3a1860dba2167a1422583c47a5e02`;
  - commit 15510c9e, with TRUST.md, SHA256SUMS (listing both hashes) and the E6 negative test on the static ELF at opt/track2 314a9da2;
  - opt-track2 `.lake/t2-check29a.log`:
    - line 341382: `NautyVerified.Hybrid.densenauty_track2: [propext, Classical.choice, Quot.sound]`;
    - line 341388: `NautyVerified.Hybrid.Sparse.sparsenauty_track2: [propext, Classical.choice, Quot.sound]`;
    - line 341393: "trust check passed: 981622 constants";
    - line 341415: EXIT 0.

  The coordinator verified it, and the bench agent checked the hashes of the source and the copy.

**Runs.** [runs/frame43-dense](runs/frame43-dense) and [runs/frame43-sparse](runs/frame43-sparse) each have 7 entrants and 14 rounds. Every output matched the expected output.

| Dense entrant | Total | vs track 4 (geomean, total) |
|---|---:|---:|
| track 3 iter 7 | 4.87 s | 2.214×, 2.862× |
| **track 2 check29a, static** | 4.95 s | **2.139×, 2.819×** |
| track 2 check28, dynamic | 5.03 s | 2.013×, 2.772× |
| track 1 (gcc runtime) G1, static | 5.21 s | 2.003×, 2.676× |
| track 1 (gcc runtime) p2h, dynamic | 5.27 s | 1.896×, 2.645× |
| track 1 (CompCert) blk | 7.59 s | 1.391×, 1.838× |
| track 4 (proved) | 13.95 s | 1 |

| Sparse entrant | Total | vs track 4 (geomean, total) |
|---|---:|---:|
| track 3 sparse iter 3 | 2.16 s | 1.168×, 1.299× |
| track 1 (gcc runtime) G1, static | 2.16 s | 1.148×, 1.299× |
| **track 2 check29a, static** | 2.27 s | **1.133×, 1.236×** |
| track 1 (gcc runtime) unr, dynamic | 2.23 s | 1.020×, 1.258× |
| track 2 check27a, dynamic | 2.34 s | 1.002×, 1.198× |
| track 1 (CompCert) blk | 2.71 s | 0.891×, 1.032× |
| track 4 (proved) | 2.80 s | 1 |

- **Static link:** check29a against the same objects linked dynamically is 1.062× by geomean and 1.017× by total on dense, and 1.130× and 1.032× on sparse. These match track 1's static-link gain (G1 against p2h 1.057×, 1.013× in frame 42; against unr 1.133×, 1.031×). The gain is largest on short instances.
- **Standings:** dense: track 3 iteration 7 still leads, and check29a is 0.966×, 0.985× against it. Check29a now leads G1 by 1.068× and 1.054×. Sparse: iteration 3 and G1 lead, and check29a is 0.970×, 0.952× against s3 and 0.987×, 0.951× against G1.

**Host load.**
- **Dense:** CPU 38 was 3% busy before and 46% after, and the load average went from 76 to 99. Carried over against frame 42: iter 7 2.214× (2.211×), G1 2.003× (1.997×), p2h 1.896× (1.890×), check28 2.013× (2.007×), blk 1.391× (1.388×).
- **Sparse:** the load wait reached 56 and the run started at 62. CPU 78 was 4% busy before and 3% after, and the load average went from 62 to 104. Carried over against frame 42 (28 rounds, under load): s3 1.168× (1.167×), G1 1.148× (1.146×), unr 1.020× (1.011×), check27a 1.002× (0.995×), blk 0.891× (0.886×).

### Frame 44 (sparse): track 3 sparse iteration 4

**Sparse run under load.** The load average rose from 91 to 260 during a 30-minute wait (target below 60), so under the coordinator's fallback the run used 32 rounds (twice 16, for 8 entrants), and user-mode cycles were recorded too. Compare entrants only within this frame. The carried-over ratios still agree with frame 43, which ran near quiet, to within 0.004. Dense is unchanged, and its curves use [runs/frame43-dense](runs/frame43-dense).

**Entrant.** Track 3 sparse iteration 4, `3a6f81828508b0a5bdebf31bc5439c9c5ac5a4cb5deb0940d606df935b728f7d`, opt/track3 1d95ff52 (receipt and TRUST row 4 at b2216f55). It adds a `t3s_cheapautom` leaf at 0x40dd00: cheapautom_sg's counts are kept in registers, and the routine returns FALSE early. `dispatch_sparse`'s cheapautom slot is repointed, and the contract is unchanged. Its log is `~/track3-scratch/logs/check_trust_s4.log`:
- line 223811: `Track3.sparse_elf_correct: [propext, Classical.choice, Quot.sound]`;
- line 223829: "trust check passed: 69297 constants";
- line 223835: EXIT 0.

The coordinator verified it, and the bench agent checked the hashes of the source and the copy. Iteration 3 stays as a lighter curve. The provenance is in `entrants-frame44.json`.

**Run.** [runs/frame44-sparse](runs/frame44-sparse) has 8 entrants and 32 rounds. Every output matched the expected output. The cycles are from `ucount`, the minimum of 3 runs on CPU 37 at a load average of 152–157 (`runs/frame44-sparse/cycles.json`).

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 sparse iter 4** | 2.36 s | **1.196×, 1.339×** | 1.257×, 1.407× |
| track 3 sparse iter 3 | 2.44 s | 1.167×, 1.293× | 1.210×, 1.347× |
| track 1 (gcc runtime) G1, static | 2.44 s | 1.146×, 1.293× | 1.210×, 1.362× |
| track 2 check29a, static | 2.56 s | 1.132×, 1.232× | 1.187×, 1.289× |
| track 1 (gcc runtime) unr, dynamic | 2.51 s | 1.020×, 1.256× | 1.166×, 1.359× |
| track 2 check27a, dynamic | 2.65 s | 1.001×, 1.193× | 1.135×, 1.280× |
| track 1 (CompCert) blk | 3.07 s | 0.892×, 1.028× | 0.962×, 1.077× |
| track 4 (proved) | 3.16 s | 1 | 1 |

- **Iteration 4:** 1.025× faster than iteration 3 by geomean and 1.036× by total. It leads sparse: 1.043× and 1.035× ahead of G1, and 1.056× and 1.086× ahead of check29a.

**Host load.** CPU 71 was 0% busy before and 6% after, and the load average went from 256 to 148. Track 4's total was 3.16 s, against about 2.79 s when quiet. Carried over against frame 43: s3 1.167× (1.168×), G1 1.146× (1.148×), check29a 1.132× (1.133×), unr 1.020× (1.020×), check27a 1.001× (1.002×), blk 0.892× (0.891×).

### Frame 45 (sparse): track 2 check29 and track 3 sparse iteration 5

**Sparse run under load.** The load average stayed at 137–146 through a 30-minute wait (target below 60), so under the fallback the run used 32 rounds (twice 16, for 8 entrants), and user-mode cycles were recorded too. Compare entrants only within this frame. Dense is unchanged: check29's dense ELF is byte-identical to check29a's (`34daf98b…`), and its curves use [runs/frame43-dense](runs/frame43-dense).

**Entrants.** The provenance is in `entrants-frame45.json`. Sparse iteration 3 and check27a were dropped. Iteration 4 and check29a stay as lighter curves.
- **Track 2 check29 (sparse):** `42a4ad8471756f8f5847a36318b16a9f39ca9cf47d9546a0021220a2dd4d904e`. `refine_sg` sorts the hit cells with a bitmap (`part_bm`), on the static runtime, and needs BMI1/BMI2 (`tzcnt`, `shlx`). It is commit 0eddecab, with TRUST.md and SHA256SUMS at opt/track2 517d788f, which lists this hash and the unchanged dense `34daf98b…`. The ELF was copied from opt-track2-bm `.lake/t2-cl/B4/c29/`. That worktree has since been removed, and the same bytes are at opt-track2 `.lake/t2-check29/sparse-external/sparse-hybrid`. Its log is opt-track2 `.lake/t2-check29.log`:
  - line 267759: `'NautyVerified.Hybrid.Sparse.sparsenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 342012: "trust check passed: 982093 constants";
  - line 342034: EXIT 0.
- **Track 3 sparse iteration 5:** `ddb03f2dd498a6926478eeb8fbf7b60f7014ce0e7a974f79f572ef8455c156fa`, which adds a 4-digit fast path in `t3s_nv_write`, re-proved (opt/track3 1765e31b; receipt and TRUST row 5 at 3592daf8). Its log is `~/track3-scratch/logs/check_trust_s5.log`:
  - line 223731: `Track3.sparse_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 223749: "trust check passed: 69226 constants";
  - line 223754: EXIT 0.

The coordinator verified both. The bench agent checked the hashes of the source and the copy.

**Run.** [runs/frame45-sparse](runs/frame45-sparse) has 8 entrants and 32 rounds. Every output matched the expected output. The cycles are from `ucount`, the minimum of 3 runs on CPU 74 at a load average of 113–132.

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 sparse iter 5** | 2.17 s | **1.229×, 1.383×** | 1.323×, 1.459× |
| track 3 sparse iter 4 | 2.24 s | 1.195×, 1.339× | 1.250×, 1.406× |
| **track 2 check29** | 2.26 s | **1.165×, 1.328×** | 1.235×, 1.409× |
| track 1 (gcc runtime) G1, static | 2.32 s | 1.146×, 1.292× | 1.215×, 1.364× |
| track 2 check29a | 2.43 s | 1.131×, 1.235× | 1.185×, 1.287× |
| track 1 (gcc runtime) unr, dynamic | 2.41 s | 0.994×, 1.245× | 1.172×, 1.362× |
| track 1 (CompCert) blk | 2.92 s | 0.873×, 1.026× | 0.964×, 1.077× |
| track 4 (proved) | 3.00 s | 1 | 1 |

- **Iteration 5:** 1.028× faster than iteration 4 by geomean and 1.033× by total. It leads sparse: 1.054× and 1.042× ahead of check29, and 1.072× and 1.070× ahead of G1.
- **Check29:** 1.030× faster than check29a by geomean and 1.075× by total. That puts track 2 ahead of G1 on sparse (1.017×, 1.027×).

**Host load.** The runner's 5-second sample found CPU 85 1% busy when it picked it, but recorded it as 28% busy just before the run and 3.5% after. The load average went from 139 to 110. Track 4's total was 3.00 s, against about 2.79 s when quiet. The static carried-over entrants reproduce frame 44 to within 0.001: G1 1.146×, s4 1.195× (1.196×), check29a 1.131× (1.132×). The two dynamically linked entrants are low: unr 0.994× against 1.020×, and blk 0.873× against 0.892×. Their cycle ratios are normal (unr 1.172×, blk 0.964×), so the drop is load on process startup, not a change in the code.

### Frame 46 (both sides): track 2 check30 (dense) and track 3 sparse iteration 6

**The dense run is near quiet; the sparse run is under load.** Dense ran at 14 rounds on a near-quiet host (load average 65 falling to 53). On sparse, the load average stayed at 122–136 through a 30-minute wait (target below 60), so under the fallback the run used 28 rounds (twice 14, for 7 entrants), and user-mode cycles were recorded for both sides. Compare entrants only within each run.

**Entrants.** The provenance is in `entrants-frame46.json`. Dropped: check28 (dense), and sparse iteration 4 and check29a (sparse). Check29a (dense) and sparse iteration 5 stay as lighter curves.
- **Track 2 check30 (dense):** `f912bc8daaa4b111c18321ad1dc2f6216a9f00ed05aa77f8cca2ceb2869fe43c`. `refine_core` zeroes memory with 16-byte `vmovdqu` blocks before the word loops, and the code is re-proved. It is static on the G1 runtime and needs LZCNT and AVX. The code is commit fd5ead36 in opt-track2-c30, and TRUST.md and `experiments/hybrid/SHA256SUMS` listing this hash are at opt/track2 1cb63e11. The sidecar hashes are `asm.json` `d1453a6c…` and `dense.s` `8742c99c…`. Its log is opt-track2-c30 `.lake/t2-check30.log`:
  - line 269209: `'NautyVerified.Hybrid.densenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 343464: "trust check passed: 982301 constants";
  - line 343486: EXIT 0.
- **Track 3 sparse iteration 6:** `e9c5befa08f04c2209b322ecfea271a3ac35c985646bab06999f99d1b049b764`, the NT count slice `t3s_ntcount` via route M, re-proved (opt/track3 8716b492, the merge of t3/n6; ELF from opt-track3 `.lake/verified-opt/track3/frames/e9c5befa/sparse`). Its log is `~/track3-scratch/logs/check_trust_s6.log`:
  - line 225649: `Track3.sparse_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 225667: "trust check passed: 69798 constants";
  - line 225672: EXIT 0.

The coordinator verified both. The bench agent checked the hashes of the source and the copy.

**Dense run.** [runs/frame46-dense](runs/frame46-dense) has 7 entrants and 14 rounds, on CPU 13 (0.5% busy before the run, 0% after), with track 4 at 13.97 s. Every output matched the expected output. The cycles are from `ucount`, the minimum of 3 runs on CPU 71 at a load average of 123–148.

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 2 check30** | 4.51 s | **2.276×, 3.099×** | 2.470×, 3.205× |
| track 3 iter 7 | 4.90 s | 2.193×, 2.847× | 2.382×, 2.945× |
| track 2 check29a | 4.98 s | 2.123×, 2.805× | 2.284×, 2.895× |
| track 1 (gcc runtime) G1, static | 5.24 s | 1.990×, 2.664× | 2.123×, 2.738× |
| track 1 (gcc runtime) p2h, dynamic | 5.33 s | 1.846×, 2.618× | 2.109×, 2.747× |
| track 1 (CompCert) blk | 7.65 s | 1.367×, 1.826× | 1.473×, 1.884× |
| track 4 (proved) | 13.97 s | 1 | 1 |

- **Check30:** 1.072× faster than check29a by geomean and 1.105× by total. By cycles it is 1.081× and 1.107×, close to the coordinator's counts of 1.083× and 1.111×. Track 2 now leads dense: 1.038× and 1.089× ahead of iteration 7, and 1.144× and 1.163× ahead of G1.

**Dense attempts and lineup.** Two earlier 28-round attempts under load are kept. [runs/frame46-dense-first](runs/frame46-dense-first) ran on CPU 4 at a load average of 177 falling to 124, with track 4 at 14.43 s. It reproduces the quiet run to within 0.002 (check30 2.279×, iteration 7 2.195×, check29a 2.123×, G1 1.991×). [runs/frame46-dense-slow](runs/frame46-dense-slow) ran on CPU 188, with track 4 at 19.07 s and the static ratios about 2.5% high. It is an outlier and is not used. The carried-over static ratios are 0.01–0.02 below frame 43 (iteration 7 2.193× against 2.214×, check29a 2.123× against 2.139×, G1 1.990× against 2.003×). The quiet run and the first attempt agree on this, so it is a lineup effect (check28 replaced by check30), as in frame 37. Check30's lead over check29a is 1.072–1.081× by geomean and 1.104–1.106× by total across all three runs.

**Sparse run.** [runs/frame46-sparse](runs/frame46-sparse) has 7 entrants and 28 rounds, on CPU 98 (0.5% busy before the run, 40% after), at a load average of 122–136, with track 4 at 3.29 s (about 2.79 s when quiet). The cycles are from `ucount`, the minimum of 3 runs on CPU 24 at a load average of 120–144.

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 sparse iter 6** | 2.28 s | **1.251×, 1.439×** | 1.354×, 1.516× |
| track 3 sparse iter 5 | 2.36 s | 1.231×, 1.393× | 1.324×, 1.459× |
| track 2 check29 | 2.46 s | 1.167×, 1.337× | 1.235×, 1.407× |
| track 1 (gcc runtime) G1, static | 2.53 s | 1.148×, 1.299× | 1.214×, 1.361× |
| track 1 (gcc runtime) unr, dynamic | 2.62 s | 1.005×, 1.254× | 1.169×, 1.359× |
| track 1 (CompCert) blk | 3.19 s | 0.882×, 1.031× | 0.963×, 1.077× |
| track 4 (proved) | 3.29 s | 1 | 1 |

- **Iteration 6:** 1.016× faster than iteration 5 by geomean and 1.033× by total. By cycles it is 1.023× and 1.039×. It leads sparse: 1.071× and 1.076× ahead of check29, and 1.089× and 1.108× ahead of G1.

**Sparse load.** The static carried-over entrants reproduce frame 45 to within 0.002: G1 1.148× (1.146×), check29 1.167× (1.165×), and iteration 5 1.231× (1.229×). Their cycle ratios also match frame 45 to within 0.001.

### Frame 47 (sparse): track 2 check31 and track 3 sparse iteration 7

**Sparse run under load.** The load average stayed at 80–176 through a 30-minute wait (target below 60), so under the fallback the run used 32 rounds (twice 16, for 8 entrants), and user-mode cycles were recorded too. Compare entrants only within this frame. Dense waits for check32, and its curves use [runs/frame46-dense](runs/frame46-dense).

**Entrants.** The provenance is in `entrants-frame47.json`. Sparse iteration 5 was dropped. Check29 and sparse iteration 6 stay as lighter curves.
- **Track 2 check31 (sparse):** `740105abe3f91ce01fd33110777109874a9c5b5124de189f374fdfd1c31a385c`. In `refine_sg` it adds rotations and unrolls with the `ja` back-edges, re-proved. It is opt/track2 d947290d, whose TRUST.md and SHA256SUMS list this hash. The ELF was copied from opt-track2-c31 `.lake/t2-check31/sparse-external/sparse-hybrid`. That worktree is being removed, so copies of its log and SHA256SUMS are kept in `.lake/verified-opt/track2-check31/`. Its log is `.lake/t2-check31.log`:
  - line 269617: `'NautyVerified.Hybrid.Sparse.sparsenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 343870: "trust check passed: 982432 constants";
  - line 343892: EXIT 0.
- **Track 3 sparse iteration 7:** `73ddc63f1cbac8edbb285b694bf60fd2f4547c6e9be6fd9fde4fcddf54836f07`. The trivial-pass segment of `refine_sg` is re-proved against gcc's code (opt/track3 5630db70, after the t3/s7 merges 0d42a955 and 2c6bddd8). Its log is `~/track3-scratch/logs/check_trust_s7.log`:
  - line 233203: `Track3.sparse_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 233221: "trust check passed: 71208 constants";
  - line 233226: EXIT 0.

The coordinator verified both. The bench agent checked the hashes of the source and the copy.

**Run.** [runs/frame47-sparse](runs/frame47-sparse) has 8 entrants and 32 rounds, on CPU 13 (0.5% busy before the run, 13% after), at a load average of 205 falling to 182, with track 4 at 3.34 s. Every output matched the expected output. The cycles are from `ucount`, the minimum of 3 runs on CPU 105 at a load average of 150–177.

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 sparse iter 7** | 2.28 s | **1.259×, 1.464×** | 1.377×, 1.563× |
| track 3 sparse iter 6 | 2.34 s | 1.241×, 1.425× | 1.350×, 1.516× |
| **track 2 check31** | 2.42 s | **1.186×, 1.381×** | 1.261×, 1.473× |
| track 2 check29 | 2.51 s | 1.166×, 1.332× | 1.238×, 1.409× |
| track 1 (gcc runtime) G1, static | 2.58 s | 1.142×, 1.293× | 1.216×, 1.363× |
| track 1 (gcc runtime) unr, dynamic | 2.70 s | 0.975×, 1.236× | 1.167×, 1.362× |
| track 1 (CompCert) blk | 3.26 s | 0.862×, 1.024× | 0.961×, 1.076× |
| track 4 (proved) | 3.34 s | 1 | 1 |

- **Iteration 7:** 1.014× faster than iteration 6 by geomean and 1.027× by total (cycles 1.020× and 1.031×). It leads sparse: 1.062× and 1.060× ahead of check31, and 1.102× and 1.132× ahead of G1.
- **Check31:** 1.017× faster than check29 by geomean and 1.037× by total (cycles 1.019× and 1.045×), and 1.038× and 1.068× ahead of G1.

**Host load and the first attempt.** The first attempt, [runs/frame47-sparse-first](runs/frame47-sparse-first), ran on CPU 48. That CPU was 100% busy afterwards, and track 4 took 3.67 s. Its static entrants' geomeans were within 0.005 of frame 46, but their totals were about 0.02 high. It agrees on the pairwise ratios (iteration 7 vs iteration 6 1.011× and 1.026×; check31 vs check29 1.018× and 1.045×), and it is kept but not used. In the primary run, the static carried-over entrants are 0.001–0.010 below frame 46: G1 1.142× against 1.148×, check29 1.166× against 1.167×, and iteration 6 1.241× against 1.251×. Their cycle ratios match frame 46 to within 0.004.

### Frame 48 (dense): track 2 check32 and track 3 dense iteration 8

**Dense run under load.** The load average stayed at 97–327 through a 30-minute wait (target below 80), then reached 568. Under the fallback the run used 32 rounds (twice 16, for 8 entrants), and user-mode cycles were recorded too. Compare entrants only within this frame. Sparse is unchanged, and its curves use [runs/frame47-sparse](runs/frame47-sparse).

**Entrants.** The provenance is in `entrants-frame48.json`. Check29a was dropped. Check30 and iteration 7 stay as lighter curves.
- **Track 2 check32 (dense):** `be314ffa9099495f5f04d63824f9788aabe9dbd6c87314cfbdfced7cc1acb0b0`. The `permset_core` leaf is now in assembly (at 0x40b040) and is re-proved. It is opt/track2 1ed7f47e, whose TRUST.md and SHA256SUMS list this hash. The ELF was copied from opt-track2 `.lake/t2-check32/external/dense-hybrid`, and its log and SHA256SUMS were copied to `.lake/verified-opt/track2-check32/`. The `asm.json` sidecar is `ade5afd8…`. Its log is `.lake/t2-check32.log`:
  - lines 270094–270095: `sparsenauty_track2` and `'NautyVerified.Hybrid.densenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 344426: "trust check passed: 985429 constants";
  - line 344449: EXIT 0.
- **Track 3 dense iteration 8:** `bac6ab7be07c6ffc0ed83f49188513b0b7f3750e177406239bb1a7e970a809ee`. `t3_isautom` uses `popcnt` (IApc), re-proved (opt/track3 59ddab68, the merge of t3/d8; ELF from `~/track3-scratch/l11/rb/b-f24eaaee/dense`). Its log is `~/track3-scratch/logs/check_trust_d8.log`:
  - line 126032: `Track3.dense_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 126041: "trust check passed: 39291 constants";
  - line 126046: EXIT 0.

The coordinator verified both. The bench agent checked the hashes of the source and the copy.

**Run.** [runs/frame48-dense](runs/frame48-dense) has 8 entrants and 32 rounds, on CPU 75 (13% busy before the run, 62% after), at a load average of 149 rising to 204, with track 4 at 15.58 s. Every output matched the expected output. The cycles are from `ucount`, the minimum of 3 runs on CPU 82 at a load average of 136–237.

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 2 check32** | 4.89 s | **2.380×, 3.184×** | 2.608×, 3.306× |
| **track 3 iter 8** | 5.03 s | **2.346×, 3.096×** | 2.543×, 3.187× |
| track 2 check30 | 5.01 s | 2.290×, 3.108× | 2.481×, 3.231× |
| track 3 iter 7 | 5.45 s | 2.215×, 2.860× | 2.382×, 2.943× |
| track 1 (gcc runtime) G1, static | 5.86 s | 2.000×, 2.659× | 2.127×, 2.750× |
| track 1 (gcc runtime) p2h, dynamic | 5.91 s | 1.876×, 2.636× | 2.107×, 2.757× |
| track 1 (CompCert) blk | 8.53 s | 1.377×, 1.826× | 1.471×, 1.885× |
| track 4 (proved) | 15.58 s | 1 | 1 |

- **Check32:** 1.039× faster than check30 by geomean and 1.024× by total (cycles 1.051× and 1.023×). Track 2 keeps the dense lead: 1.014× and 1.028× ahead of iteration 8 (cycles 1.025× and 1.037×), and 1.190× and 1.197× ahead of G1.
- **Iteration 8:** 1.059× faster than iteration 7 by geomean and 1.083× by total (cycles 1.068× and 1.083×). It is ahead of check30 by geomean (1.024×) but slightly behind it by total (0.997×).

**Host load, first attempt and lineup.** The first attempt, [runs/frame48-dense-first](runs/frame48-dense-first), ran on CPU 181. The runner found it 98% busy just before the run and 38% after. The load average went from 177 to 158, and track 4 took 14.71 s. It agrees with the primary run to within 0.007 on every ratio (check32 vs check30 1.039× and 1.024×, iteration 8 vs iteration 7 1.060× and 1.080×), and it is kept. In both runs, the carried-over entrants are 0.010–0.015 above frame 46: iteration 7 2.215× against 2.193×, check30 2.290× against 2.276×, and G1 2.000× against 1.990×. Their cycle ratios match frame 46 to within 0.011. As in frames 37 and 46, this is a lineup effect (check29a dropped, two entrants added).

**Supporting run (frame48q-dense).** After a host restart, the load average fell to about 15, and the frame-48 lineup was re-run at 16 rounds as a quiet reference: [runs/frame48q-dense](runs/frame48q-dense), on CPU 18, which was 0% busy before the run. The load rose from 31 to 147 during the run, CPU 18 was 46% busy afterwards, and track 4 took 15.80 s, so it is not a clean quiet reference. Its ratios agree with the primary run to within 0.013: check32 2.367× and 3.149×, iteration 8 2.334× and 3.070×, check30 2.282× and 3.077×, iteration 7 2.209× and 2.848×, G1 1.991× and 2.644×. Check32 vs check30 is 1.037× and 1.023×, iteration 8 vs iteration 7 1.056× and 1.078×, and check32 vs iteration 8 1.014× and 1.026×. It is not drawn in frames.json.

### Frame 49 (dense): track 2 check33 and track 3 dense iteration 11

**Dense run under load.** The load average stayed at 122–248 through a 30-minute wait (target below 80). Under the fallback the run used 32 rounds (twice 16, for 8 entrants), and user-mode cycles were recorded too. Compare entrants only within this frame. Sparse is unchanged, and its curves use [runs/frame47-sparse](runs/frame47-sparse).

**Entrants.** The provenance is in `entrants-frame49.json`. Iteration 7 and check30 were dropped. Check32 and iteration 8 stay as lighter curves. Track 3's iterations 9 (`a61af7e2…`) and 10 (`71b9b266…`) were accepted but not measured.
- **Track 2 check33 (dense):** `44668f13b83a82419ba069bbce19e76a1ab5ab37fefe2f6e2b33ea13a7eef823`. `refine_cells` gets the ow2nm one-word and pair modes, and `refine_trivial` gets vTn, re-proved. It needs POPCNT, LZCNT, AVX, BMI1 and BMI2. It is opt/track2 e3f1b946 (the merge of opt/track2-c33b), with TRUST.md and SHA256SUMS listing this hash at 2ce9b93a. The ELF was copied from opt-track2 `.lake/t2-check33/external/dense-hybrid`, and its log and SHA256SUMS were copied to `.lake/verified-opt/track2-check33/`. Its `asm.json` sidecar (`ade5afd8…`) is byte-identical to check32's. Its log is `.lake/t2-check33.log`:
  - lines 273268–273269: `sparsenauty_track2` and `'NautyVerified.Hybrid.densenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 347600: "trust check passed: 986101 constants";
  - line 347622: EXIT 0.
- **Track 3 dense iteration 11:** `e34b4a48a20ad825490fcdaa3077077eea36294106914e11fdb93a26a3f6bfdb`. TC2b reworks `t3_targetcell` and adds `t3_tcR`, re-proved (opt/track3 999fb5b9, the merge of t3/i11; ELF from `~/track3-scratch/l11/rb/b-c2ef8852/dense`). Its log is `~/track3-scratch/logs/check_trust_d11.log`:
  - line 130648: `Track3.dense_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 130657: "trust check passed: 41225 constants";
  - line 130662: EXIT 0.

The coordinator verified both. The bench agent checked the hashes of the source and the copy.

**Run.** [runs/frame49-dense](runs/frame49-dense) has 8 entrants and 32 rounds, on CPU 115 (1% busy before the run, 18% after), at a load average of 140 rising to 145, with track 4 at 15.26 s. Every output matched the expected output. The cycles are from `ucount`, the minimum of 3 runs on CPU 112 at a load average of 172–251.

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 iter 11** | 4.41 s | **2.588×, 3.457×** | 2.891×, 3.607× |
| **track 2 check33** | 4.49 s | **2.513×, 3.402×** | 2.776×, 3.563× |
| track 2 check32 | 4.81 s | 2.375×, 3.175× | 2.603×, 3.308× |
| track 3 iter 8 | 4.95 s | 2.342×, 3.081× | 2.542×, 3.190× |
| track 1 (gcc runtime) G1, static | 5.72 s | 2.000×, 2.670× | 2.127×, 2.753× |
| track 1 (gcc runtime) p2h, dynamic | 5.80 s | 1.880×, 2.631× | 2.110×, 2.760× |
| track 1 (CompCert) blk | 8.32 s | 1.384×, 1.834× | 1.472×, 1.886× |
| track 4 (proved) | 15.26 s | 1 | 1 |

- **Iteration 11:** 1.105× faster than iteration 8 by geomean and 1.122× by total (cycles 1.137× and 1.130×). Track 3 retakes the dense lead: 1.030× and 1.016× ahead of check33 (cycles 1.041× and 1.012×), and 1.294× and 1.295× ahead of G1.
- **Check33:** 1.058× faster than check32 by geomean and 1.071× by total (cycles 1.066× and 1.077×), and 1.257× and 1.274× ahead of G1.

**Host load.** The carried-over entrants reproduce frame 48 to within 0.005: G1 2.000× (2.000×), iteration 8 2.342× (2.346×), check32 2.375× (2.380×), p2h 1.880× (1.876×), and blk 1.384× (1.377×, within 0.007).

### Frame 50 (sparse): track 2 check34 and track 3 sparse iteration 8

**Sparse run under load.** The load average stayed at 100–176 through a 30-minute wait (the target is below 60). Under the fallback, the run used 28 rounds (twice 14, for 7 entrants) and also recorded user-mode cycles. Compare entrants only within this frame. Dense is unchanged, and its curves use [runs/frame49-dense](runs/frame49-dense).

**Entrants.** The provenance is in `entrants-frame50.json`. Sparse iteration 6, check29 and track 1 blk were dropped from the sparse side as superseded (blk stays on dense). Check31 and sparse iteration 7 stay as lighter curves. Both new ELFs are statically linked.
- **Track 2 check34 (sparse):** `1dbf7173940a152edc7666ece061aeee0785760926176f3b03adc9135966bd52`. It moves `nv_put_core` into assembly, re-proved. It is opt/track2 ca478454, whose TRUST.md and SHA256SUMS list this hash. The commit also adds an E6 negative test: a moved start and a corrupted loop back-edge are both rejected. The ELF was copied from opt-track2 `.lake/t2-check34/sparse-external/sparse-hybrid`. Copies of its log, SHA256SUMS and sidecars (asm.json `325249e2…`) are kept in `.lake/verified-opt/track2-check34/`. Its log is `.lake/t2-check34.log`:
  - line 274128: `'NautyVerified.Hybrid.Sparse.sparsenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 348552: "trust check passed: 992657 constants";
  - line 348576: EXIT 0.
- **Track 3 sparse iteration 8:** `781872eb9503d97c4d35024948bc38a0b0e8c5d7da7029f4a9ec00ba24d804d7`. It adds n16 and XA2 (`t3s_nv_read_e`; `rdcall_e`, `l13_dead` and `edge_loop` re-proved). It is opt/track3 844a43e5 (merge of t3/s8i, receipt ae91f19e). The ELF was copied from `~/track3-scratch/l11/rb/b-ae91f19e/sparse`. Its log is `~/track3-scratch/logs/check_trust_s8.log`:
  - line 239459: `Track3.sparse_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 239477: "trust check passed: 73846 constants";
  - line 239482: EXIT 0.

The coordinator verified both. The bench agent checked the hashes of the source and the copy.

**Run.** [runs/frame50-sparse](runs/frame50-sparse) has 7 entrants and 28 rounds. It ran on CPU 39 (0% busy before the run, 0.5% after) at a load average of 115 rising to 119, with track 4 at 2.95 s. Every output matched the expected output. The cycles come from `ucount`, taking the minimum of 3 runs on CPU 70 at a load average of 114–117, measured while the wall-time run was going.

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 sparse iter 8** | 1.94 s | **1.286×, 1.522×** | 1.421×, 1.631× |
| track 3 sparse iter 7 | 2.01 s | 1.258×, 1.467× | 1.371×, 1.555× |
| **track 2 check34** | 2.07 s | **1.207×, 1.427×** | 1.306×, 1.531× |
| track 2 check31 | 2.14 s | 1.184×, 1.381× | 1.259×, 1.470× |
| track 1 (gcc runtime) G1, static | 2.29 s | 1.141×, 1.289× | 1.214×, 1.358× |
| track 1 (gcc runtime) unr, dynamic | 2.39 s | 0.974×, 1.236× | 1.172×, 1.361× |
| track 4 (proved) | 2.95 s | 1 | 1 |

- **Iteration 8:** 1.022× faster than iteration 7 by geomean and 1.038× by total (cycles 1.036× and 1.049×). It leads sparse: 1.065× and 1.066× ahead of check34 (cycles 1.088× and 1.066×), and 1.127× and 1.181× ahead of G1.
- **Check34:** 1.019× faster than check31 by geomean and 1.034× by total (cycles 1.037× and 1.041×), and 1.058× and 1.107× ahead of G1.

**Host load.** The carried-over entrants reproduce frame 47 to within 0.002 by geomean: iteration 7 1.258× against 1.259×, check31 1.184× against 1.186×, G1 1.141× against 1.142×, and unr 0.974× against 0.975×. Their cycle ratios are within 0.006 of frame 47. Track 4's total (2.95 s) is lower than in frame 47 (3.34 s) because the load was lower.

### Frame 51 (dense and sparse): track 3 dense iteration 12 and track 2 check36

**Both runs under load.** Dense waited 30 minutes at a load average of 96–160 (the target is below 80). Sparse then waited 30 minutes at 94–700 (the target is below 60). Under the fallback, each side used 28 rounds (twice 14, for 7 entrants) and also recorded user-mode cycles. Compare entrants only within this frame.

**Entrants.** The provenance is in `entrants-frame51.json`. All three new ELFs are statically linked. Dropped as superseded: dense iteration 8, check32 and blk, and sparse check31. Iteration 11, check33 (dense) and check34 (sparse) stay as lighter curves.
- **Track 3 dense iteration 12:** `fa61e9f920de6b06d83752cb91d2972eeaf45819a1d3b079055b716fd2843014`. It adds M1 (`t3_rout`, `t3_rsel`), re-proved. It is opt/track3 d14ddbcc, the merge of t3/i12. The ELF was copied from `~/track3-scratch/l11/rb/b-a57ba8be/dense`. Its log is `~/track3-scratch/logs/check_trust_d12.log`:
  - line 131680: `Track3.dense_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 131689: "trust check passed: 41811 constants";
  - line 131694: EXIT 0.
- **Track 2 check36:** dense `5879bf8953373c7d532e0555d62c65b7baf3179c57c6e5411d05e6b946353b3a` and sparse `30e7068ec91b9aac7867574374f57ade4add261de26d8190f85b8713f587b302`. It replaces `cheapautom` (dense) and `isautom_sg_core` and `cheapautom_sg` (sparse) with their Kraken-proved routines. It is opt/track2 970e96d0 (the merge of opt/track2-c36); its check36 commit 5dfae722 lists both hashes in TRUST.md and SHA256SUMS. The ELFs were copied from opt-track2 `.lake/t2-check36/{external/dense-hybrid,sparse-external/sparse-hybrid}`. Copies of the log, SHA256SUMS and `asm.json` are kept in `.lake/verified-opt/track2-check36/`. Its log is `.lake/t2-check36.log`:
  - lines 276857–276858: `'NautyVerified.Hybrid.Sparse.sparsenauty_track2'` and `'NautyVerified.Hybrid.densenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 351518: "trust check passed: 1010698 constants";
  - line 351545: EXIT 0.

The coordinator verified all three. The bench agent checked the hashes of the source and the copy.

**Dense run.** [runs/frame51-dense](runs/frame51-dense) has 7 entrants and 28 rounds. It ran on CPU 52 (2% busy before the run, 12% after) at a load average of 101 rising to 246, with track 4 at 14.58 s. Every output matched the expected output. The cycles come from `ucount`, taking the minimum of 3 runs on CPU 75 at a load average of 100–109.

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 iter 12** | 3.92 s | **2.752×, 3.717×** | 3.109×, 3.925× |
| track 3 iter 11 | 4.26 s | 2.586×, 3.423× | 2.887×, 3.583× |
| **track 2 check36** | 4.25 s | **2.556×, 3.429×** | 2.831×, 3.603× |
| track 2 check33 | 4.31 s | 2.515×, 3.382× | 2.769×, 3.552× |
| track 1 (gcc runtime) G1, static | 5.52 s | 1.997×, 2.641× | 2.123×, 2.738× |
| track 1 (gcc runtime) p2h, dynamic | 5.61 s | 1.861×, 2.599× | 2.107×, 2.746× |
| track 4 (proved) | 14.58 s | 1 | 1 |

- **Iteration 12:** 1.064× faster than iteration 11 by geomean and 1.086× by total (cycles 1.077× and 1.095×). It leads dense: 1.077× and 1.084× ahead of check36 (cycles 1.098× and 1.089×), and 1.378× and 1.408× ahead of G1.
- **Check36 (dense):** 1.016× faster than check33 by geomean and 1.014× by total (cycles 1.022× and 1.014×), and 1.280× and 1.298× ahead of G1.

**Sparse run.** [runs/frame51-sparse](runs/frame51-sparse) has 7 entrants and 28 rounds. It ran on CPU 71 (5.6% busy before the run, 6.6% after) at a load average of 104 rising to 149, with track 4 at 2.96 s. Every output matched the expected output. The cycles were measured on CPU 47 (minimum of 3) at a load average of 106–112.

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 sparse iter 8** | 1.93 s | **1.297×, 1.531×** | 1.423×, 1.636× |
| track 3 sparse iter 7 | 2.02 s | 1.264×, 1.466× | 1.378×, 1.565× |
| **track 2 check36** | 1.97 s | **1.250×, 1.497×** | 1.379×, 1.622× |
| track 2 check34 | 2.07 s | 1.209×, 1.431× | 1.312×, 1.537× |
| track 1 (gcc runtime) G1, static | 2.28 s | 1.149×, 1.294× | 1.219×, 1.364× |
| track 1 (gcc runtime) unr, dynamic | 2.39 s | 0.986×, 1.239× | 1.178×, 1.362× |
| track 4 (proved) | 2.96 s | 1 | 1 |

- **Iteration 8** still leads sparse: 1.037× and 1.023× ahead of check36 (cycles 1.032× and 1.009×), and 1.026× and 1.045× ahead of iteration 7.
- **Check36 (sparse):** 1.034× faster than check34 by geomean and 1.046× by total (cycles 1.051× and 1.055×), and 1.088× and 1.157× ahead of G1.

**Host load and the second sparse attempt.** On dense, the static carried-over entrants reproduce frame 49 to within 0.003 by geomean: iteration 11 2.586× against 2.588×, check33 2.515× against 2.513×, and G1 1.997× against 2.000×. Their totals are 0.02–0.03 lower because the load rose during the run, and p2h (dynamic) is 1.861× against 1.880×. On sparse, the carried-over entrants sit 0.002–0.012 above frame 50 (G1 1.149× against 1.141×, iteration 7 1.264× against 1.258×), and their cycle ratios move up by 0.002–0.007 as well. So a second attempt was run, [runs/frame51-sparse-second](runs/frame51-sparse-second), on CPU 65 (31% busy before, 70% after) at a load average of 166–195, with track 4 at 2.93 s. Its carried-over entrants are 0.000–0.007 above frame 50. It agrees with the primary on the pairwise ratios to within 0.007: iteration 8 vs check36 1.031× and 1.020×, check36 vs check34 1.030× and 1.045×, and iteration 8 vs iteration 7 1.019× and 1.038×. It is kept but not drawn.

### Frame 52 (dense and sparse): track 3 dense iteration 15, track 2 check42 and track 3 sparse iteration 9

**Near-quiet host, 14 rounds.** Unlike frames 50 and 51, both sides ran without the under-load fallback: the 1-minute load average was 31 when dense started (the targets are below 80 for dense and below 60 for sparse) and 52 when sparse started. Each side used 14 rounds (7 entrants) and also recorded user-mode cycles. Every bench.py run held the shared lock `~/.cache/nv-bench.lock`. The carried-over dense entrants come out 0.01–0.03 above frame 51, which ran under load; compare entrants within this frame.

**Entrants.** The provenance is in `entrants-frame52.json`. All three new ELFs are statically linked. Dropped as superseded: dense iteration 11 and check33, and sparse iteration 7. Iteration 12 and check36 (dense) and iteration 8 (sparse) stay as lighter curves. Track 2's sparse ELF is unchanged since frame 51 (check36, `30e7068e…`), with check34 kept lighter.
- **Track 3 dense iteration 15:** `d34f7a0fe1edb49557ece27060ac245e6cef1bc4e1ec44f6bdc3076803ab83c5`. It adds NW, IU, TS and B4 on top of iteration 14 (EW4, an exact sparse-pair `isautom`) and iteration 13 (EQ, WS, B2); neither of those was measured on its own. It is opt/track3 f06305cc, the merge of t3/i15 46ef0a91. The ELF was copied from `~/track3-scratch/l11/rb/b-46ef0a91/dense`. Its log is `~/track3-scratch/logs/check_trust_d15.log` (no `sorryAx`):
  - line 145647: `Track3.dense_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 145656: "trust check passed: 45594 constants";
  - line 145661: EXIT 0.
- **Track 2 check42 (dense):** `6e2002d3507fe750a9b1001e8863e75f8554ebba7d7445e0fbb6a331c570ad52`. It adds a two-phase moved-point check in `isautom_core` (`IaBits.twoPhase_eq_run`) and includes check35, check37, check39 and check40, none measured on its own. It is opt/track2 e824a4dc, the merge of opt/track2-c42, whose SHA256SUMS lists this hash; the clean-checkout check.sh ran at a183b8a1. The ELF was copied from opt-track2 `.lake/t2-check42/external/dense-hybrid`. Copies of the log, SHA256SUMS and `asm.json` (`367fe60a…`) are kept in `.lake/verified-opt/track2-check42/`. Its log is `.lake/t2-check42.log` (no `sorryAx`):
  - lines 286991–286992: `'NautyVerified.Hybrid.Sparse.sparsenauty_track2'` and `'NautyVerified.Hybrid.densenauty_track2' depends on axioms: [propext, Classical.choice, Quot.sound]`;
  - line 361786: "trust check passed: 1019421 constants";
  - line 362098: EXIT 0.
- **Track 3 sparse iteration 9:** `49933eab36c50d958133fbf8cfeafd848169443101283501fd2169f2d3bd748c`. It adds ICA, DV3 (a branchless BFS edge step in `distvals`) and CS (`refine_sg`'s ACTIVE/CELLSTART initialisation, unrolled). It is opt/track3 70260596, the merge of t3/s9d e04edfb3. The ELF was copied from `~/track3-scratch/l11/rb/b-e04edfb3/sparse`, which is byte-identical to `~/track3-scratch/l12/base/sparse-49933eab`. Its log is `~/track3-scratch/logs/check_trust_s9.log` (no `sorryAx`):
  - line 256902: `Track3.sparse_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 256920: "trust check passed: 78182 constants";
  - line 256925: EXIT 0.

The coordinator verified all three. The bench agent checked the hashes of the source and the copy.

**Dense run.** [runs/frame52-dense](runs/frame52-dense) has 7 entrants and 14 rounds. It ran on CPU 44 (4.0% busy before the run, 12.9% after) at a load average of 31 rising to 60, with track 4 at 14.12 s. Every output matched the expected output. The cycles come from `ucount`, taking the minimum of 3 runs on CPU 65 at a load average of 35–43.

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 2 check42** | 3.21 s | **3.136×, 4.401×** | 3.583×, 4.673× |
| **track 3 iter 15** | 3.33 s | **3.093×, 4.244×** | 3.550×, 4.504× |
| track 3 iter 12 | 3.76 s | 2.780×, 3.760× | 3.119×, 3.953× |
| track 2 check36 | 4.08 s | 2.572×, 3.460× | 2.834×, 3.613× |
| track 1 (gcc runtime) G1, static | 5.30 s | 2.006×, 2.665× | 2.127×, 2.752× |
| track 1 (gcc runtime) p2h, dynamic | 5.38 s | 1.867×, 2.623× | 2.109×, 2.758× |
| track 4 (proved) | 14.12 s | 1 | 1 |

- **Check42** now leads dense. It is 1.219× faster than check36 by geomean and 1.272× by total (cycles 1.264× and 1.294×). Iteration 15 against check42 is 0.986× and 0.964× (cycles 0.991× and 0.964×). Check42 is 1.563× and 1.652× ahead of G1.
- **Iteration 15:** 1.113× faster than iteration 12 by geomean and 1.129× by total (cycles 1.138× and 1.139×), and 1.542× and 1.593× ahead of G1.

**Sparse run.** [runs/frame52-sparse](runs/frame52-sparse) has 7 entrants and 14 rounds. It ran on CPU 114 (7.7% busy before the run, 7.9% after) at a load average of 52–55, with track 4 at 2.79 s. Every output matched the expected output. The cycles were measured on CPU 61 (minimum of 3) at a load average of about 48.

| Sparse entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 sparse iter 9** | 1.74 s | **1.337×, 1.604×** | 1.475×, 1.717× |
| track 3 sparse iter 8 | 1.81 s | 1.299×, 1.539× | 1.421×, 1.633× |
| **track 2 check36** | 1.85 s | **1.253×, 1.508×** | 1.376×, 1.620× |
| track 2 check34 | 1.94 s | 1.215×, 1.442× | 1.311×, 1.538× |
| track 1 (gcc runtime) G1, static | 2.15 s | 1.149×, 1.299× | 1.217×, 1.363× |
| track 1 (gcc runtime) unr, dynamic | 2.23 s | 1.002×, 1.253× | 1.176×, 1.362× |
| track 4 (proved) | 2.79 s | 1 | 1 |

- **Iteration 9** leads sparse: 1.030× faster than iteration 8 by geomean and 1.043× by total (cycles 1.038× and 1.051×), and 1.067× and 1.064× ahead of check36 (cycles 1.072× and 1.060×).

**Host load and reproducibility.** On sparse, the carried-over entrants reproduce frame 51 to within 0.006: iteration 8 1.299× against 1.297×, check36 1.253× against 1.250×, check34 1.215× against 1.209×, and G1 1.149× against 1.149×. On dense, the static carried-over entrants sit 0.009–0.028 above frame 51's under-load run (iteration 12 2.780× against 2.752×, check36 2.572× against 2.556×, G1 2.006× against 1.997×, and 2.000× in frame 49). Their pairwise ratio moved less (iteration 12 against check36 is 1.081×, against 1.077× in frame 51), which fits the known shift of about 0.01 whenever the dense lineup changes, plus the lighter load. No run was repeated.

### Frame 53 (dense only): track 3 dense iteration 16

**Dense only.** The sparse side is carried over from frame 52 ([runs/frame52-sparse](runs/frame52-sparse)): track 3's sparse ELF is still `49933eab…`, which iteration 16 leaves unchanged, and track 2's sparse ELF is still check36. The dense run used 14 rounds (7 entrants) at a load average of 53–73 and also recorded user-mode cycles. Every bench.py run held the shared lock `~/.cache/nv-bench.lock`.

**Entrants.** The provenance is in `entrants-frame53.json`. Dropped as superseded: iteration 12. Iteration 15 and check36 stay as lighter curves (check36 keeps the lineup at 7 entrants, so 14 rounds stays valid).
- **Track 3 dense iteration 16:** `fdc25843934da9ccaed94a229dd3690e2758fe080da7dda4b72e440851a0755f` (static). It adds MT2 (M2, WE2, PW2 and TP) to iteration 15. It is opt/track3 02760bc6, the merge of t3/i16 1dcb4371. The ELF was copied from `~/track3-scratch/l11/rb/b-1dcb4371/dense`. Its log is `~/track3-scratch/logs/check_trust_d16.log` (no `sorryAx`):
  - line 150626: `Track3.dense_elf_correct: [propext, Classical.choice, Quot.sound]`;
  - line 150635: "trust check passed: 46846 constants";
  - line 150640: EXIT 0.

  The matching sparse check, `check_trust_s16.log`, passes with 80534 constants (line 264061, EXIT 0 at 264066) for the unchanged `49933eab…`.

The coordinator verified it. The bench agent checked the hashes of the source and the copy.

**Dense run.** [runs/frame53-dense](runs/frame53-dense) has 7 entrants and 14 rounds. It ran on CPU 163 (6.8% busy at the pick; the runner's own before-sample reads 23%, after 6.5%) at a load average of 73 falling to 53, with track 4 at 14.01 s. Every output matched the expected output. The cycles come from `ucount`, taking the minimum of 3 runs on CPU 99 (the quietest CPU left, 18% busy) at a load average of 74–87.

| Dense entrant | Total (wall) | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| **track 3 iter 16** | 3.14 s | **3.223×, 4.466×** | 3.721×, 4.711× |
| **track 2 check42** | 3.17 s | **3.130×, 4.427×** | 3.583×, 4.674× |
| track 3 iter 15 | 3.27 s | 3.092×, 4.280× | 3.546×, 4.499× |
| track 2 check36 | 4.04 s | 2.569×, 3.472× | 2.834×, 3.614× |
| track 1 (gcc runtime) G1, static | 5.23 s | 2.006×, 2.681× | 2.127×, 2.753× |
| track 1 (gcc runtime) p2h, dynamic | 5.31 s | 1.874×, 2.640× | 2.108×, 2.757× |
| track 4 (proved) | 14.01 s | 1 | 1 |

- **Iteration 16** retakes the dense lead. It is 1.030× faster than check42 by geomean and 1.009× by total (cycles 1.039× and 1.008×), and 1.042× and 1.043× faster than iteration 15 (cycles 1.049× and 1.047×).

**Attempts and reproducibility.** The wait for a load below 64 started at 13:49 at a load of 103. Two attempts were stopped at the CPU pick before they measured anything, because the picked CPU was busy, which is a technical failure declared in advance. The first picked CPU 115 at 44% busy (14:51, after waiting for another agent's lock). The second picked CPU 118 at 20% (15:44). Their logs are kept in `.lake/verified-opt/frame53-dense-busypick{,2}.log`. The third attempt waited for a quiet CPU inside the lock, then started bench.py. The carried-over entrants reproduce frame 52 to within 0.006: check42 3.130× against 3.136×, iteration 15 3.092× against 3.093×, check36 2.569× against 2.572×, and G1 2.006× against 2.006×. Their cycle ratios agree to within 0.004. No completed run was repeated.

### Corpus: 149 instances, the same graphs for dense and sparse

| Family | Instances | n |
|---|---:|---|
| bliss-ag | 3 | 171–351 |
| bliss-cfi | 16 | 200–500 |
| bliss-mz | 9 | 160–480 |
| bliss-triang | 5 | 325–435 |
| cfi | 7 | 378–1050 |
| circulant-12 | 8 | 640–3072 |
| circulant-1248 | 7 | 641–2049 |
| cubic | 6 | 128–768 |
| grid | 3 | 1024–2304 |
| hadamard | 3 | 512–2048 |
| hypercube | 3 | 512–2048 |
| johnson | 13 | 378–2016 |
| kneser | 11 | 231–1326 |
| latin | 6 | 441–2025 |
| lattice | 9 | 361–1849 |
| multipede | 5 | 176–616 |
| paley | 4 | 577–1181 |
| projective-plane | 3 | 614–1986 |
| random | 9 | 512–3072 |
| shrunken-multipede | 3 | 228–420 |
| sparse-random | 3 | 1024–3072 |
| steiner | 5 | 286–1334 |
| tree | 3 | 1024–3072 |
| union | 5 | 512–2048 |

The 5 ms floor was applied with the probe's timings, which used a subprocess pipe and ran about 1 ms slower than the runner. With the runner's lower-overhead boundary, the smallest track-4 instances take 1.1 ms; process startup for the static ELF is about 1 ms.
- Sparse is the faster variant, so on the same graph set many sparse instances sit at 1–3 ms and are startup-dominated.
- The `bliss-ag` exception (under 5 ms in both variants) is recorded in the manifest.

### Exploration (not frames)

**(a) The existing standalone dense assembly search** (`experiments/optimization/standalone`, ELF `5f972bfe…45c6`, reproduced byte for byte) against track 4 dense, at the same boundary: [runs/explore-standalone-dense](runs/explore-standalone-dense), CPU 40, 6 rounds, all outputs correct.
- Totals: standalone 52.22 s, track 4 14.72 s.
- Paired geomean speedup of the standalone over track 4: **0.319×**; total-time ratio **0.282×**.
- On the 59 instances where track 4 takes over 50 ms (search-dominated, not I/O): geomean 0.326×, total-time ratio 0.284×.
- The standalone is faster on only 2 of 149 instances (tree2048, tree3072).
- It still links glibc stdio dynamically. Even so, its search alone is about 3× slower than track 4. Track 3 route (b) would start far below the speed floor; route (a), seeding from track 4's gcc output, starts at it.

**(b) Kraken census** ([census/census.md](census/census.md), [census/census.json](census/census.json); script [kraken_census.py](kraken_census.py)). Every `.text` instruction (llvm-objdump, AT&T) was elaborated by Kraken's own parser at the pinned revision 7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21, fetched into `.lake/verified-opt/kraken`. Every `Instr` that elaborates has an interpretation in `Kraken.X64.Semantics`, so "not accepted" means "no decoding and no semantics". The run includes a negative and a positive control.
- **dense:** 243 of 12,119 instructions are not accepted, in 38 shapes.
- **sparse:** 277 of 16,209 instructions are not accepted, in 41 shapes.

The gaps, by kind:
- **Sign extension** `cltq` (dense 101, sparse 108), `cltd` (2) and `cwtl` (1). These are on hot paths: `refine`, `refine_sg`, `othernode0`, `targetcell`, `isautom`, `doref`, `maketargetcell`, `main`, `nv_write`.
- **`syscall`** (23, all in the freestanding layer) and **`hlt`** (1, `_start`). Track 3 and track 4 need a syscall model in any case.
- **`btsq $imm, mem`** (1, `nauty`).
- **SSE2 integer and moves:** `pxor`, `por`, `pand`, `pandn`, `movd`/`movq` between GPR and xmm, `movq` xmm↔mem, `psrldq`, `pcmpeqd`, `psubd`, `psubq`, `paddq`. These appear in `targetcell`, `fmptn`, `doref`, `sortparallel`, `shortprune`, `longprune`, `addpermutation`, `copy_sg`, `memset`, `calloc` and `main`.
- **SSE3/SSSE3/SSE4.1/SSE4.2 from gcc's default x86-64-v2:** `movddup`, `pabsd` (in `doref`), `pminsd` (in `fmptn`), `pinsrq` (in `nauty` and `addpermutation`), `pmovsxdq`, `pcmpgtq` and `pblendvb` (all in `copy_sg`, sparse only).
- **Scalar double-precision SSE2:** `movsd`, `comisd`, `mulsd`, `divsd`, `addsd`, `subsd`, `cvtsi2sd`, `cvttsd2si`. These are in `grouporder`, `firstpathnode0`, `extra_level`, `writegroupsize` (group-size arithmetic) and `ran_init_time` (not reachable).
- **Indirect branches:** `jmp *table(,%reg,8)` for switch tables (29 in each ELF) is accepted once the AT&T `*` is dropped. Kraken models `jmp %reg` and `jmp mem` without it.

`popcnt` and `bsr` (from `-mpopcnt` and `__builtin_clzl`) are accepted.


## Track 4: the ELFs

`track4/build.sh` builds both ELFs from scratch and writes `build.json` (copied to [track4/receipt.json](track4/receipt.json)).

1. It fetches the official nauty 2.9.3 tarball (`https://users.cecs.anu.edu.au/~bdm/nauty/nauty2_9_3.tar.gz`, SHA-256 `9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b`, the hash HexGraphIso's SPEC pins) and runs `./configure --enable-generic` in a fresh copy.
2. It takes `CC` and `CFLAGS` from the generated makefile, and checks that the makefile's `libnautyL` rule is `-DWORDSIZE=64 <unit>.c`. On this host configure selects **`gcc -O4 -mpopcnt`**. libtool's static-object command is `gcc -O4 -mpopcnt -c -DWORDSIZE=64 nauty.c -o nautyL.o`.
3. It checks that every pinned file in `c/nauty-2.9.3` matches `SHA256SUMS` and is byte-identical to the tarball's file. This includes `nauty.h` and `naututil.h`, which this configure run regenerates byte for byte.
4. It compiles:
   - nauty (`nauty nautil naugraph nausparse schreier naurng`) and the harness (`dense_main.c`, `sparse_main.c`) with `gcc -O4 -mpopcnt -c -DWORDSIZE=64 -Dmalloc=nauty_zalloc`;
   - `zalloc.c` with `gcc -O4 -mpopcnt -c -DWORDSIZE=64`;
   - the freestanding layer with the same flags plus `-ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-strict-aliasing`.

   It then links with `gcc -static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack`. The exact command lines are in the receipt.

**Deviations from nauty's own build, and why:**
- `-Dmalloc=nauty_zalloc` comes from the harness contract (`c/flags.sh`): every allocation is zero-filled.
- `WORDSIZE=64` is nauty's `L` library variant, as the contract requires.
- The contract's `HAVE_HWPOPCNT=0`/`HAVE_HWLZCNT=0` are **not** used. They exist only because CompCert cannot compile the builtins. Track 4 keeps configure's `HAVE_HWPOPCNT=1`/`HAVE_HWLZCNT=1` (`__builtin_popcountl`/`__builtin_clzl`). The values computed are identical, and so is the output (checked below).
- libc is replaced by the freestanding layer. libtool, and nauty's other units (traces, gtools, ...), are not used.

**Judgement call:** this gcc build defaults to `--with-arch_64=x86-64-v2` (Amazon Linux 2023). So "no `-march`" still means x86-64-v2 code: SSE3/SSSE3/SSE4.1/SSE4.2/POPCNT. That is gcc's default here, not a flag configure adds, so it is kept, as the plan's "exactly what configure selects" requires. The census below shows the SSE4 instructions this brings in. Pass `-march=x86-64` to get the SSE2 baseline if Kraken coverage makes that preferable; that would be a deliberate deviation.

**Freestanding layer** ([track4/start.S](track4/start.S), [track4/freestanding.c](track4/freestanding.c)):
- `_start` aligns the stack and calls `nv_start`, which runs `main`, flushes and exits.
- The only system calls are `read` (fd 0), `write` (fd 1; fd 2 only for the malformed-input diagnostic), `mmap` (anonymous) and `exit`.
- `nv_read`/`nv_write` reproduce `io_stdio.c`'s text format (`scanf("%ld")`, `printf("%ld\n")`) with 64 KiB buffers.
- `malloc` is a bump allocator over mmap'd 4 MiB chunks that never reuses memory. `free` is a no-op. gcc compiles `zalloc.c`'s malloc-and-zero loop into `calloc`. The layer's `calloc` zero-fills explicitly, so zero-filling does not rely on the kernel.
- The layer supplies `memset` and `memcpy`, which gcc emits.
- The libc entry points nauty reaches only on paths the pinned configuration never takes are traps that exit with status 127. These are `fprintf`, `fwrite`, `putc`, `fputc`, `gettimeofday` and the `stdin`/`stdout`/`stderr` objects.
- No `.init_array`, no TLS, no dynamic section.

**Checks:**
- Two builds in different directories give the same hashes.
- `track4/check_fixtures.sh` finds all 104 fixture runs (52 graphs × 2 variants) byte-identical to the stock CompCert binaries and to the recorded golden outputs.
- `expected.py` finds the same on all 149 × 2 corpus instance-variants.

## Corpus

[corpus.py](corpus.py) does the following.
- **`generate`** imports hex-dev's `scripts/bench/graphiso_corpus.py` read-only, with `--max-n 3072 --max-hard-n 2048`, the arguments of its comparison sweep. That gives 333 graphs in 20 families. It adds the 64 bliss graphs from the pinned archives of `experiments/threeway/bliss.py`, then encodes each graph once from a sorted edge list for both harnesses. The hex-dev file hash and its last commit are recorded in the manifest.
- **`probe`** times the track-4 ELFs whole-process on all 397 candidates, with a 10 s timeout.
- **`select`** applies the trim rule:
  1. Keep an instance only if track 4 finishes within 5 s in both variants and takes at least 5 ms in at least one. A family with fewer than 3 such instances keeps its 3 largest under 5 s; this applies only to `bliss-ag`, which never reaches 5 ms.
  2. Then, while the dense total exceeds 15 s, drop the largest remaining instance of the family with the largest dense total. Never take a family below 3 instances.
- **`materialize`** regenerates exactly the manifest's inputs and checks their hashes.

[corpus/manifest.json](corpus/manifest.json) pins, for every kept instance:
- the input SHA-256 for both encodings;
- the expected output's SHA-256 and length for both variants;
- the probe times;
- every dropped candidate, with its reason.

[expected.py](expected.py) produces the expected output with HexGraphIso. That is `nvDenseBench` (experiments/threeway/DenseBench.lean, no arguments) for dense and `nvSparseExpected` for sparse; both print `TraceRun.emitted` generators, labelling, orbits, canonical graph and statistics. It then requires stock CompCert and track 4 to reproduce that output byte for byte. All 298 instance-variants agreed.

## Runner

[bench.py](bench.py) is the consolidated whole-process runner. Entrants are listed in [entrants.json](entrants.json).

- **Boundary.** Each observation is one fresh process, with stdin a file and stdout a tmpfs file. Wall time runs from just before fork/exec to the return of `wait4`.
- **Checks on every observation.** Exit status 0, empty stderr, and the SHA-256 of the whole output equal to the manifest's expected output. A mismatch aborts the run.
- **CPU.** Runner and child are pinned to one CPU. `--cpu auto` picks the least busy CPU over 5 s. The selected CPU's busy fraction, the host mean and the load average are recorded before and after the run.
- **Schedule.** At least 6 rounds per instance. The entrant orders are position balanced: every permutation equally often for up to three entrants. The instance order is shuffled from the seed.
- **Timeouts.** A timeout is recorded as `timeout`, and that entrant's remaining rounds on the instance are recorded as `skipped-after-timeout`. It is never imputed; the cactus curve just stops earlier.
- **Records.**
  - `run.json`: seed, CPU, CPU model, load, toolchains, repository revision, manifest hash, entrant hashes.
  - `samples.csv`: every raw sample with wall, user and system time.
  - `cases.csv`: the per-instance median.

## Plots

- [cactus.py](cactus.py) renders one frame and variant. The x-axis is instances solved; the y-axis is the per-instance median wall time on a log scale. The caption names the artifact and theorem, plus each curve's solved count, paired geometric-mean speedup and total-time ratio against track 4.
- [animate.py](animate.py) renders every frame of [frames.json](frames.json) to a PNG per variant, then assembles `<variant>.gif` and `<variant>.mp4`. The MP4 uses the ffmpeg shipped in `imageio-ffmpeg`.
- Track 4 is grey. Until frame 40 the dense track 4 curve is labelled "proof pending" (sparse is proved from frame 38); from frame 41 both sides are drawn as proved. HexGraphIso is dashed.
- A frame's optional `plot_note` is printed as the first caption line. Frame 15 uses it to flag the change of trusted I/O.
- Committed outputs are in [figures/](figures).

```sh
python3 -m venv .lake/verified-opt/plot-env
.lake/verified-opt/plot-env/bin/pip install matplotlib==3.10.8 imageio-ffmpeg==0.8.2
.lake/verified-opt/plot-env/bin/python experiments/verified-opt/animate.py \
    experiments/verified-opt/frames.json experiments/verified-opt/figures
```

## Reproduce

```sh
# stock CompCert binaries (track 1 baseline); CompCert configured at /tmp/CompCert
scripts/build_binary.sh .lake/packages/compcert4lean /tmp/CompCert .lake/verified-opt/stock-dense --check
scripts/build_binary.sh .lake/packages/compcert4lean /tmp/CompCert .lake/verified-opt/stock-sparse --sparse --check
experiments/verified-opt/track4/build.sh
experiments/verified-opt/track4/check_fixtures.sh .lake/verified-opt/track4 \
    .lake/verified-opt/stock-dense/dense .lake/verified-opt/stock-sparse/sparse
lake build nvDenseBench nvSparseExpected
python3 experiments/verified-opt/corpus.py materialize experiments/verified-opt/corpus/manifest.json .lake/verified-opt/inputs
python3 experiments/verified-opt/bench.py experiments/verified-opt/entrants.json dense  NEW_DIR --cpu auto
python3 experiments/verified-opt/bench.py experiments/verified-opt/entrants.json sparse NEW_DIR --cpu auto
# Kraken census (pinned checkout built with `lake build Kraken.X64.Parser`)
python3 experiments/verified-opt/kraken_census.py KRAKEN_CHECKOUT \
    .lake/verified-opt/track4/dense .lake/verified-opt/track4/sparse --out OUT
```

To rebuild the corpus from scratch, run `corpus.py generate DIR`, then `probe DIR/candidates.json PROBE.json --cpu N`, then `select`, then `expected.py`. Probe timings depend on the host, so a re-selection on another machine can differ; the committed manifest is the corpus.
