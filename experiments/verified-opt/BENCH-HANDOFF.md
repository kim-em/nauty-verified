# Benchmark handoff

This note is for whoever adds the next frame to the cactus animation. Frames 0–53 exist, each committed separately on branch opt/bench (not pushed). [README.md](README.md) describes the corpus, the runner, the plots and every frame. This note covers the procedure and the pitfalls.

**New agent: read "Start here (after frame 53)" first.** It has the current lineup, standings and procedure.

All paths are relative to the opt-bench worktree root, `/local/home/kmorrsn/nauty-verified.worktrees/opt-bench`. Work only in this worktree. Treat the other tracks' worktrees (opt-track1, opt-track2, opt-track3, …) as read-only: copy their artifacts out, and never write to them.

## Adding a frame

### 1. Check the artifact

- **Hash:** `sha256sum` the ELF in the source worktree and compare it with the hash the coordinator gives. Do the same for the sidecar files (`asm.json`, `*.s`, `names.json`, `*.o`), and record those hashes in `frames.json`.
- **Commit:** `git log --oneline -1 <commit>` in the source worktree. To see what C changed since the last frame, run `git diff --stat <prev> <commit> -- c/`. This is how frames 16–18 confirmed that only `zalloc.c` or `io_stdio.c` changed.
- **Track 1 guard log:** cite `.lake/guard-<name>-axioms.log` for the end-to-end theorems' axioms (since frame 27). For `.lake/guard-<name>.log`, run `grep -n "candidateCertified' depends\|Full C proof\|aligned\|^Built" .lake/guard-<name>.log | tail -4`. Record the line numbers. Expect `[propext, Classical.choice, Quot.sound]`, then "Full C proof passed…" and, since frame 19, "aligned N functions to 64 bytes".
- **Track 2 check log:** for `.lake/t2-checkNN.log`, grep for `_track2' depends` and `trust check passed`. Also check the ELF hash against `git show <commit>:experiments/hybrid/SHA256SUMS`.
- **Stale or overwritten logs:** a log can be overwritten by a failed re-run. In frame 20, `guard-sv-dense.log` held only a usage error. Look for a byte-identical rebuild (same ELF, `.s` and `asm.json` hashes). If you find one, cite its log and record the substitution. If you don't, say so.
- **Claims about trusted code:** when a claim concerns trusted code (I/O, zalloc), compare `git show <commit>:c/harness/<file> | sha256sum` across the commits involved. Frames 15, 17, 18 and 21 record these hashes.
- **Copy:** copy the files to `.lake/verified-opt/<short-name>/` and re-hash the copy. `bench.py` checks the hash again and records it in `run.json`.

### 2. Write the entrants file

Create `experiments/verified-opt/entrants-frameNN.json` with the form `{"dense": [...], "sparse": [...]}`. Leave a side empty if that side is unchanged. Each entrant is `{"label", "role", "path" (relative to the worktree root), "build"}`. Put the provenance in "build": the commit, the guard directory, "sha256 checked".

Pair the new artifact against:
- the previous frame's entrant on the same track (same-assembly or same-track baseline);
- the other track's current best;
- track 4;
- any extra intermediate builds the coordinator asks for (frames 19 and 22).

Reuse labels across frames for the same ELF. `frames.json` curves refer to entrants by label.

The number of rounds must be a multiple of the entrant count: 8 rounds for 4 entrants, 10 for 5. With 3 or fewer, the runner uses all permutations, so the count must be a multiple of 6.

### 3. Choose a CPU and run

1. Check the host: `ps -eo pcpu,args --sort=-pcpu | head` and `cat /proc/loadavg`. There are 192 CPUs. Lean or lake builds using 10–50 cores are common.
2. Wait for a quiet CPU: `python3 experiments/verified-opt/quiet_cpu.py`. It exits once the quietest CPU is under 5% busy.
3. Start the run, and record **bench.py's own PID**:

   ```sh
   cd /local/home/kmorrsn/nauty-verified.worktrees/opt-bench
   nohup python3 experiments/verified-opt/bench.py experiments/verified-opt/entrants-frameNN.json dense \
       experiments/verified-opt/runs/frameNN-dense --cpu auto --rounds 8 > .lake/verified-opt/frameNN-dense.log 2>&1 &
   echo $! > .lake/verified-opt/frameNN-dense.pid
   ```

   Run the two sides one after the other, not concurrently. Concurrent runs might pick the same CPU and would load each other.
4. Read the first log line, `picked CPU N (busy X over 5 s)`. If X is well above 5%, stop the run (it was 33% in frame 20). Then kill its process, remove `runs/frameNN-*.partial` and its `/dev/shm/nv-bench-*` directory, wait for a quiet CPU, and restart.
5. Wait on the PID without spinning: `while kill -0 $PID 2>/dev/null; do sleep 15; done` as a background command. Never use `until ! pgrep -f …`. A dense run with 4 entrants and 8 rounds takes about 7 minutes; sparse takes about 3.
6. The last log line must read `149 graphs x R rounds, outputs all matched`. The runner compares every output's sha256 with the corpus manifest. On success it renames `OUT.partial` to `OUT`.

**The PID lesson (frame 22).** I once started bench.py inside `python3 quiet_cpu.py && nohup python3 bench.py … &`. The whole `a && b` list then ran in a background subshell, so `$!` was the subshell's PID, and a later `pgrep -f` also matched the wrapper. The wait loop returned while bench.py was still at instance 30. Run `quiet_cpu.py` in the foreground first, then start bench.py as its own `nohup … &` and take `$!`. Confirm with `ps -o pid,ppid,args -p $PID` that the PID belongs to `python3 …/bench.py`.

### 4. Paired-baseline sanity checks

Compute ratios with `cactus.stats`:

```sh
.lake/verified-opt/plot-env/bin/python -c "
import sys; sys.path.insert(0, 'experiments/verified-opt'); import cactus as c
r = c.load_run('experiments/verified-opt/runs/frameNN-dense')
s = c.stats(r, 'track4-gcc-generic', 'NEW-LABEL'); print(s)"   # geomean = speedup vs ref (>1 faster)
```

`stats(run, ref, entrant)` returns `solved`, `paired`, `geomean` (reference time / entrant time), `total_ratio`, `total_s` and `ref_total_s`.

Before trusting a run, check that a carried-over entrant reproduces its previous ratio against track 4, to within about 0.005. Examples are clpair at 1.178–1.179× and track 2 at 1.340–1.344×. Absolute times move by up to 10% with host load, while paired ratios do not. If the carried-over ratio has moved, re-run. Frame 12 kept its busy sparse run as `runs/frame12-sparse-busy` and re-ran. Always report the host load you saw (`run.json` holds `load_before`/`load_after`).

Track 4 totals on a quiet host are about 13.96 s dense and 2.76–2.87 s sparse.

### 5. Add the frame to frames.json

Deep-copy the last frame in Python and edit the copy. Write the file with `json.dump(..., indent=1, ensure_ascii=False)` plus a trailing newline. A frame has these fields:

- `id`, `title`. Keep titles short; anything over about 45 characters is clipped in the PNG.
- `runs: {dense, sparse}`. Point an unchanged side at the previous frame's run.
- `artifact`, `theorem`, `audit`: one string per variant, kept short because they are printed in the caption.
- `guard`: a detailed record per variant and track, with the commit, command, audit lines and their log source lines, the artifact hashes, the copy note, and any caveats. This is where precision goes.
- `track4_entrant: "track4-gcc-generic"`.
- `curves`: a list of `{entrant, label, proved, color, variants, versus, versus2, runs}`.
  - `versus`/`versus2` add an extra ratio to the caption.
  - `runs` overrides the run for that curve; HexGraphIso still points at `runs/frame0-*`.
  - Colours: track 1 `#257de0`, track 1 extra or intermediate `#9ec5f0`, track 2 `#00b894`, track 3 `#8e5bd6`, HexGraphIso `#f47230` (dashed, `reference: true`). Track 4 is grey; it is proved on both sides from frame 41.
  - Every curve's `entrant` and `versus` entrant must exist in that frame's run.
- `plot_note`: optional. It is printed as the first caption line and states anything that makes this frame not comparable with earlier ones: a trusted-I/O change, a trusted-base change, alignment, a widened theorem.
- `regression`: when the new artifact is slower than its predecessor, record `{variant: {vs, geomean, total_ratio, cause}}`. Frames keep regressions.
- `notes`: a full prose record, including the host load.

### 6. README, render and commit

1. Insert a `### Frame NN (...)` section into `README.md` just before `### Corpus: 149 instances`. Give the artifact hashes, the theorem, the audit log lines, the run directory, a ratio table per variant and a load paragraph. State trust-base or comparability changes in bold at the top. Use plain wording and avoid unexplained shorthand.
2. Re-render everything:

   ```sh
   cd experiments/verified-opt && rm -rf figures && ../../.lake/verified-opt/plot-env/bin/python animate.py frames.json figures
   ```

3. Look at `figures/<variant>/frame-NN.png`. If the caption runs into the axes, shorten the `artifact`, `theorem`, `audit` or `plot_note` strings.
4. Commit: `git add experiments/verified-opt && git commit -m "verified-opt: frame NN, …"`. Do not push.

The PNGs, GIFs and MP4s are committed. `runs/` holds `run.json`, `samples.csv` and `cases.csv`.

## Host-load notes

- The host is shared (AMD EPYC 9R14, 192 CPUs). Load averages of 30–190 have been seen. Single lake builds can use about 50 cores, and `falcon-sensor-bpf` uses 3–5 cores all the time.
- The runner pins every process to one CPU and samples that CPU and the host before and after the run. A selected CPU can turn busy mid-run (59% after, in frame 20). Paired, interleaved rounds absorb most of this, which is why step 4 checks the carried-over ratios.
- The host rebooted between frames 15 and 16, and the kernel went from 6.12.116 to 6.12.120. Nothing needed lives in /tmp: everything is under `.lake/verified-opt`, and stdout goes to `/dev/shm/nv-bench-*`, which the runner removes. After a reboot, re-hash the ELFs and check that `.lake/verified-opt/inputs` (298 files) and `plot-env` exist.

## Current entrants (after frame 39)

| Side | Label | Path | sha256 | Source |
|---|---|---|---|---|
| dense | `track3-iter6` | `.lake/verified-opt/track3-iter6/dense` | `ef354d36faaabc78967b85ee731303a1dc2f2975c1d4afeb551a7f31d695fb80` | opt/track3 f998ac27, receipt 9db5228b (frame 37; current dense best by geomean and total) |
| dense | `track2-check26` | `.lake/verified-opt/track2-check26/external/dense-hybrid` | `75808a14cef8274869313e5ad8b73ef7be225037570a98944a435dce70bcd362` | opt/track2 18eeac48, artifact 2bac2807 on opt/track2-bc (frame 37; bestcell_core in asm) |
| dense | `track3-iter5` | `.lake/verified-opt/track3-iter5/dense` | `8f340347897e2d475ea5514425d4d66208d31df003d1c18c486de579cf83e198` | opt/track3 8456c588 (frame 36) |
| dense | `track2-check25` | `.lake/verified-opt/track2-check25/external/dense-hybrid` | `6ec76cbb50df5daa0b692114b8ff66d65282d5b60f7e2172e2f5a09a1e4af7ca` | opt/track2 e1564b9b, docs 76fcc21d (frame 35; blk block shim) |
| dense | `track2-check24` | `.lake/verified-opt/track2-check24/external/dense-hybrid` | `9b09335ff3eb5cf59bba971b0eda0039c24cb9a0794cfd9530d94d7242fa61c2` | opt/track2 fc24d820, docs ca1f0dc0 (frame 33; pre-blk byte shim) |
| dense | `track3-iter4` | `.lake/verified-opt/track3-iter4/dense` | `f4c0817b002111a808e931e002f34a7bf325b858c1c345d6084ceff3119c0f3b` | opt/track3 256b5332, TRUST row 820686ed (frame 34; iterations 3 and 4) |
| dense | `track3-iter2` | `.lake/verified-opt/track3-iter2/dense` | `c6b654f965e9dcd08cf4eaab8cc2986f17fd9eda8e9a7e30912bb785038234f2` | opt/track3 4b82d7dc (frame 32) |
| dense | `track1-blk` | `.lake/verified-opt/track1-blk-dense/dense` | `8881f6672acd6cbe56971f5be64704fcd82bccaae605ead47baa4ca38c62b140` | opt/track1 5a02aae0, guard blk (frame 31; block-shim I/O) |
| dense | `track1-chexit` | `.lake/verified-opt/track1-chx-dense/dense` | `24a4eb4bfbc93d9878858b60100bb499ad38cfbab096b1394773138d40f4f623` | opt/track1 ecf5808, guard chx (frame 28) |
| dense | `track1-cellend` | `.lake/verified-opt/track1-ce-dense/dense` | `2fbb62aadf9402c58baf2337d9e3d4a4ed66660fe70d007a120b769ba5fc3436` | opt/track1 6c00f21, guard ce (frame 27) |
| dense | `track1-bcrep` | `.lake/verified-opt/track1-br-dense/dense` | `5b36681e8f0d2a475259691e68f0556723b9239237f94916db677e4432397c88` | opt/track1 3f3fa77 (frame 22) |
| dense | `track1-bcpair` | `.lake/verified-opt/track1-bp-dense/dense` | `110f38beacfd02b7845e4ab229aaa3a0e887ba6cdc8aa047f0166a31b3a833f0` | opt/track1 634fa6f (frame 22 extra) |
| dense | `track1-clpair` | `.lake/verified-opt/track1-sv-dense/dense` | `4e95f648140fa76bf44cff4a9fd2b04b1f9b193e5c12a0b2e6e82a061df9be9f` | opt/track1 52f342c (frame 20) |
| dense | `track2-check21` | `.lake/verified-opt/track2-check21/external/dense-hybrid` | `c266a74ce42efbc0ae2d62b6c52a291f13a10225cd5de386cfad9bd37f39a930` | opt/track2 06927cb (frame 25) |
| dense | `track2-check20` | `.lake/verified-opt/track2-check20/external/dense-hybrid` | `bcd664c9a2bb8ca7778279d20615c875e91309d95f41c5bc729e4ba2eebd27bd` | opt/track2 98cb581 (frame 24) |
| dense | `track2-check18` | `.lake/verified-opt/track2-check18/external/dense-hybrid` | `b1ad7d337b63ca2483317c462fb4fb44ff5c0ce5a879123228519bd659f51956` | opt/track2 5e13bd2 (frame 21) |
| dense | `track3-iter1` | `.lake/verified-opt/track3-iter1/dense` | `dd34893a00323526b3ef272c774e4731c10f77223a9b433b475437313eab18f7` | opt/track3 a7c25255 (frame 29) |
| dense | `track2-check23` | `.lake/verified-opt/track2-check23/external/dense-hybrid` | `9f230c2c2fe451e7ac0965b9d69929d5116afc224e9422c30b8bb264e6f5a1fa` | opt/track2 65fc2ab6, docs d8daa172 (frame 30) |
| dense | `track3-iter0` | `.lake/verified-opt/track3-iter0/dense` | `f4234e154aca18d2a721b85aa0accaafeb36f5bee3a81bb3e5ad1582cd94d105` | opt/track3 56feb86 (frame 23) |
| dense | `track4-gcc-generic` | `.lake/verified-opt/track4/dense` | `99bb6608b065dc49b72ea6d215199816618294cf50202bc008aed8b3edca1408` | `track4/build.sh` (reproducible) |
| dense | `hexgraphiso` | `.lake/build/bin/nvDenseBench` | (see `runs/frame0-dense/run.json`) | samples reused from `runs/frame0-dense` |
| sparse | `track3-s0` | `.lake/verified-opt/track3-s0/sparse` | `d00cf1f9372d142445fcbd96f7259b5710913ff858d24d17fcd352b4cebb0907` | opt/track3 42459cd7 (frame 39; track 4's ELF with dead code freed; 1.000× vs track 4) |
| sparse | `track2-check27a` | `.lake/verified-opt/track2-check27a/sparse-external/sparse-hybrid` | `1297f23964f4f2b29992b8c37c61c1345d52da35f87a53d02254e7c44c59d7ba` | opt/track2-sg 0030fc9f, code 9a6980cd (frame 38; current sparse best; bestcell_sg_core in asm) |
| sparse | `track2-check25` | `.lake/verified-opt/track2-check25/sparse-external/sparse-hybrid` | `a9fede90d41e068e2defd286c87c29696b0b1813f66115e1293a268c2a5b18a1` | opt/track2 e1564b9b, docs 76fcc21d (frame 35; blk block shim) |
| sparse | `track2-check24` | `.lake/verified-opt/track2-check24/sparse-external/sparse-hybrid` | `ada9f53b8698b289c6dde12585fd2319debde12cd1f4aa768d3c6ef0b378d202` | opt/track2 fc24d820, docs ca1f0dc0 (frame 33; pre-blk byte shim) |
| sparse | `track1-blk` | `.lake/verified-opt/track1-blk-sparse/sparse` | `2d20e1993e8c39bcae9a943e9de8f71c52f92e8e2aa2c634dfc7c73a80f94770` | opt/track1 5a02aae0, guard blk (frame 31; block-shim I/O) |
| sparse | `track1-chexit` | `.lake/verified-opt/track1-chx-sparse/sparse` | `faae10294de681e76f46445c79043ac16970065468ae62f092a7cbdbc5d2939f` | opt/track1 ecf5808, guard chx (frame 28) |
| sparse | `track1-bcprune` | `.lake/verified-opt/track1-ce-sparse/sparse` | `9efadae989227290e3bcaff473487c0b7dc34b5b6b80d8d8342cc57597fe9984` | opt/track1 6c00f21, guard ce (frame 27) |
| sparse | `track1-sgscan` | `.lake/verified-opt/track1-sv-sparse/sparse` | `63b70ffdb371b4c902e9e5e37902a09ede6e50a93e1803262f6dad06d1775332` | opt/track1 52f342c (frames 20–23) |
| sparse | `track2-check22` | `.lake/verified-opt/track2-check22/sparse-external/sparse-hybrid` | `985c494765bc8230ff1f6dd25fc4839eed5e8aa751077e71363984658fac9f6a` | opt/track2 88be4ec (frame 26) |
| sparse | `track2-check20` | `.lake/verified-opt/track2-check20/sparse-external/sparse-hybrid` | `1aa6e3a6879b83af8a2164b6ef71d18f46e5fe56692f030ad2dad5ad8e4c1072` | opt/track2 98cb581 (frame 24) |
| sparse | `track2-check18` | `.lake/verified-opt/track2-check18/sparse-external/sparse-hybrid` | `8a53b5f21f27599c1ed427db70dcbf2cc787333c173e6d48f892365dbd52f1f1` | opt/track2 5e13bd2 (frame 21) |
| sparse | `track2-hybrid-rebase` | `.lake/verified-opt/track2-rebase/sparse-external/sparse-hybrid` | `972a1ff5ada20a4acb62167732ba0d3158faf494cb1f397f514dd94569d73af6` | opt/track2 f940aa3 (old I/O; previous sparse track 2) |
| sparse | `track4-gcc-generic` | `.lake/verified-opt/track4/sparse` | `867f7cd0d0fe08fe3f8322e8a93811d0bee94fec27d85ade2842ff2031e78875` | `track4/build.sh`; proved since frame 38 (`Track4.Final.sparse_elf_correct`, opt-track4 TRUST.md f48b9d9d; byte-identical to the proved ELF) |
| sparse | `hexgraphiso` | `.lake/build/bin/nvSparseExpected` | (see `runs/frame0-sparse/run.json`) | samples reused from `runs/frame0-sparse` |

The latest runs are:
- dense: `runs/frame37-dense` (track 3 iter 6 and iter 5, check26, check25, blk, track 4; 12 rounds; re-run), `runs/frame37-dense-first` (the same, first attempt; agrees to within 0.006), `runs/frame36-dense` (track 3 iter 5 and iter 4, check25, track 4; 8 rounds; quiet), `runs/frame36-dense-first` (the same, first attempt), `runs/frame35-dense` (check25, check24, track 3 iter 4, blk, track 4; 10 rounds; re-run, original in `runs/frame35-dense-first`), `runs/frame34-dense` (track 3 iter 4 and iter 2, check24, blk, track 4; 10 rounds; quiet, track 4 13.94 s), `runs/frame33-dense` (check24, check23, track 3 iter 2, blk, track 4; 10 rounds; second attempt, about 0.5% low), `runs/frame33-dense-busy` (first attempt, 1–2% low), `runs/frame32-dense` (track 3 iter 2 and iter 1, check23, blk, track 4; 10 rounds; quiet host), `runs/frame31-dense` (blk, chexit, check23, track 3 iter 1, track 4; 10 rounds), `runs/frame30-dense` (check23, check21, chexit, track 3 iter 1, track 4; 10 rounds), `runs/frame29-dense` (track 3 iter 1 and iter 0, check21, chexit, track 4; 10 rounds; busy host, see the caveat below), `runs/frame28-dense` (chexit, cellend, check21, track 4), `runs/frame27-dense` (cellend, bcrep), `runs/frame25-dense` (check21, check20), `runs/frame24-dense` (with check18 and track 3) and `runs/frame22-dense` (with clpair and bcpair);
- sparse: `runs/frame39-sparse` (track 3 s0, check27a, blk, track 4; 8 rounds; re-run), `runs/frame39-sparse-first` (first attempt, carried-over ratios 0.008 low), `runs/frame38-sparse` (check27a, check25, blk, track 4; 8 rounds; re-run at load 53), `runs/frame38-sparse-busy` (first attempt, about 2% low against track 4), `runs/frame35-sparse` (check25, check24, blk, track 4; 8 rounds), `runs/frame33-sparse` (check24, check22, blk, track 4; 8 rounds), `runs/frame31-sparse` (blk, chexit, check22, track 4; 8 rounds), `runs/frame28-sparse` (chexit, bcprune, check22, track 4), `runs/frame27-sparse` (bcprune, sgscan) and `runs/frame26-sparse` (check22, check20).

Latest standings against track 4 (geomean, total), dense from frame 37 and sparse from frame 39 (check25 from frame 38):

| Entrant | Dense | Sparse |
|---|---:|---:|
| track 3 iter 6 (frame 37) | 2.118×, 2.736× | — |
| track 3 iter 5 (frame 36) | 1.918×, 2.415× | — |
| track 2 check26 (frame 37) | 1.896×, 2.549× | — |
| track 2 check27a (frame 38) | — | 1.012×, 1.205× (frame 39) |
| track 3 sparse iter 0 (frame 39) | — | 1.000×, 1.000× |
| track 2 check25 (frame 35) | 1.845×, 2.458× | 0.989×, 1.156× |
| track 1 blk (frame 31) | 1.391×, 1.828× | 0.898×, 1.036× (frame 39) |

On dense, track 3 iteration 6 leads track 2 check26 by 1.117× by geomean and 1.073× by total, all in one run. On sparse, check27a leads check25 by 1.025× and blk by 1.127× by geomean. Tracks 1 and 2 now share the block shim.

Track 1 guard logs print only `candidateCertified`'s axioms. Since frame 27, track 1 guards also write `.lake/guard-TAG-axioms.log`, which holds `#print axioms` for the end-to-end theorems. Cite it for each track 1 frame and grep it for `depends on axioms` and `exit 0`. Frame 27 cites `.lake/axioms-ce.log`, a one-off made before that convention.

Comparability caveats to carry forward:
- **Frame 37 (lineup):** every dense leader was in one 6-entrant, 12-round run. The carried-over ratios moved 0.008–0.009 against earlier frames (iter 5 1.914–1.918× against 1.906×, blk 1.391× against 1.400×), and the re-run reproduced the shifts, so they are lineup effects. Check25 came out at 1.840–1.845×.
- **Frames 35–36 (entrant-set dependence):** check25's ratio against track 4 depends on which entrants share the run. It is 1.848× and 1.857× in the original frame-35 run and its re-run (`runs/frame35-dense-first`, `runs/frame35-dense`; check24, track 3 iter 4, blk, 10 rounds). It is 1.800× and 1.808× in both frame-36 attempts (iter 5, iter 4, 8 rounds). Both settings reproduce, so neither is an outlier. Track 3 iter 4 is stable at 1.709–1.717× in both. The cause is unknown; one guess is an order or neighbour effect on the block-I/O binaries. When comparing check25 with another entrant, use ratios from a run that contains both.
- **Frame 36 (sorry warning):** track 3's check_trust logs carry a `sorry` warning from Kraken's own `Examples/IncrementDMA.lean`, outside the theorem's closure. It is noted in the README.
- **Frame 33 (I/O differs by track):** track 2 check24 links the pre-blk byte shim (`io_stdio.c` d5d96d88…, as chexit), while track 1 blk links the frame-31 block shim. The dense run's carried-over ratios are 0.3–0.6% low (check23 1.725× against 1.736× in frame 32). The first attempt, `runs/frame33-dense-busy`, was 0.6–1.7% low.
  The coordinator decided not to re-run, because the relative ratios are what matter. Frames 34–36 are done. Expected next: track 3 iteration 6 (CT3), which brings blk I/O to track 2 on both sides. Pair check25 against check24 to measure the I/O change.
- **Frame 31 (trust base):** from frame 31 the track 1 ELFs link the block shim (`io_stdio.c` 1df37ed2…, `nv_sys.h` 84ad887f…, verified `nv_io.c` 0601b013…), which completes decision 6. Track 1 chexit and earlier, and all track 2 and track 3 entrants, still use their own I/O. Track 1 guards now prove 15 end-to-end theorems, not 11.
- **Frames 31–32 (host load):** the carried-over ratios mostly returned to frame 28's level (chexit 1.371× against 1.374×). Frame 32 ran on a quiet host (CPU 179 at 3%, track 4 total 13.91 s) and reproduced frame 31's ratios to within 0.002. Frame 31 dense's CPU 17 was 93% busy afterwards, but its ratios agree with frame 32's.
- **Frame 29:** the host was loaded throughout. In all three completed runs, the carried-over ratios came out about 1% low (check21 1.550–1.560× against 1.572×; chexit 1.359–1.365× against 1.374×), and track 4's total was 14.2–14.65 s. Before relying on frame 29's run as a baseline, compare against frame 28. Waiting until the load average is below 80 (see `.lake/verified-opt/wait-frame29-load.log`) helped more than `quiet_cpu.py` alone.
- **Frame 30:** it shows the same roughly 1% low carried-over ratios as frame 29 (check21 1.561×, chexit 1.365×, track 4 total 14.29 s). The next quiet-host frame should check whether check21 returns to 1.572×.
- Since frame 25, track 2's dense C base is opt/track1 9054a47, which includes bcrep. Frame 24 (check20) used opt/track1 634fa6f (bcpair, clistca/sgloops, alignment), which is older than bcrep (3f3fa77). Track 2's TRUST.md lists only clistca and bcpair (dense) and sgloops (sparse) from 634fa6f. sgscan lives in `refine_sg`, which track 2 replaces with Kraken assembly. check18's C base was e3bbf25.
- Since frame 24, track 2 functions are 64-byte aligned.
- `track2-hybrid-rebase` (sparse) still links the old unbuffered trusted I/O.
- Frames 0–14 used the unbuffered trusted I/O; frame 15 switched to io_fast, and frame 18 to verified I/O.
- Since frame 19, track 1 functions are 64-byte aligned.
- Track 3 iteration 0 matches track 4 in time, but its disassembly is not identical to track 4's. Its symbol tables differ, and identity was not established statically.

## Frame 40 in progress (gcc runtime for track 1)

The user's ruling: track 1's C is proved via CompCert4Lean's C semantics, and **gcc is trusted at runtime**. The track 1 lead owns the gcc flags. Frame 40 answers whether track 1's C under gcc beats track 4. The entrants are in `entrants-frame40.json`, 7 per side; check the labels there.
- **Dense:** track4, track1-blk (CompCert, lighter secondary curve "track 1 (CompCert4Lean-compiled)"), **track1-p2h** (primary "track 1 (gcc runtime)", solid track 1 colour), track1-g0 (lighter starting point), track1-gcc-rt (interim, dashed, informational), track2-check27, track3-iter6.
- **Sparse:** track4 (proved), track1-blk, **track1-unr** (primary; p2h's sparse ELF is identical, be981fec), track1-g0, track2-check27a, track3-s2 (leader), track3-s0.

Artifacts are copied to `.lake/verified-opt/<label-dir>/`, and every hash was checked against what the coordinator gave:

| Label | Dense sha256 | Sparse sha256 | Source |
|---|---|---|---|
| track1-g0 | f39db43c… | c1938f06… | opt-track1 .lake/g0/gcc-g0b; opt/track1 558da227 (built 6cf96239); axioms-source.log, check-trust.log (900491, 71717), gcc-g0b.log |
| track1-p2h | ba7a2a2c… | — | opt-track1-tly .lake/guard-p2h; opt/track1 34476895 (receipt bc606295, ancestor, no c/ diff); l6/trustB.log (36436, line 70991), l6/guard-p2h.log |
| track1-unr | a3a1f779… | be981fec… | opt-track1-trv .lake/guard-unr; a0b7bc00 (receipt 07be0a1c; only gcc_flags.sh and docs after eadb67ff); trust-all.log (36427, 71057), guard-unr.log |
| track1-gcc-rt | e3158bcd… | 5397499d… | interim build by the bench agent: `track1-gcc/build.sh` with EXTRA_CFLAGS="-fwrapv -fno-strict-aliasing", track 4's static -nostdlib link via `track1-gcc/freestanding_blk.c`; all 149 outputs per side checked |
| track1-blk-gcc | cdd438e2… | 7a4c38de… | the same with track 4's flags only; built and checked but dropped from both lineups |
| track2-check27 | 5cd45c57… | — | opt/track2 20c295d5 clean; t2-check27.log 240043-4, 313991 (973389), 314010 |
| track3-s1 | — | 9adfdb0e… | opt/track3 42bc370b; check_trust_s1.log 221267/221285/221291 (replaced by s2) |
| track3-s2 | — | 350e707b… | opt/track3 0cdadc94 (HEAD 5b0a8f6b handoff only); check_trust_s2.log 222296/222314/222315-7/222320 |

- **Link mode:** G0, unr, p2h and the CompCert blk are dynamically linked against glibc (`-no-pie`, shim at -O2). Track 4 and the interim builds are `-static -nostdlib`. Comparing G0 or unr with the interim build shows the link and flag effects.
- **Host:** the load average stayed above 80 from about 05:00 to 11:00 (peak about 500). The coordinator's fallback: run anyway on the quietest CPU with 2× rounds (28), mark the frame "run under load (avg X)" in the README and frames.json, and also record per-entrant cycles (`perf stat -e cycles`, or counts.py copied into opt-bench's `.lake` and never built inside opt-track1). Report both, and compare only within the run.
- **Status:** frame 40 is done and committed: `runs/frame40-dense` and `runs/frame40-sparse` (28 rounds, under load) plus `cycles.json` in each. Next: the track 1 lead may try a static, freestanding link (the interim static build was about 9% faster than G0 by wall-time geomean on dense). When the host is quiet, re-run frame 40 at 14 rounds.

## Start here (after frame 53)

The frame-52/53 agent stopped here. Frame 53 (dense only, track 3 iteration 16) is done; its sparse side points at `runs/frame52-sparse`. Start fresh from this section. Expected next: whatever the coordinator hands over (track 2 dense after check42, track 3 dense after iteration 16, track 3 sparse after s9; track 2 sparse is parked at check36). Keep 7 entrants per side so 14 rounds (28 under load) stays valid: drop the superseded lighter curve on the new artifact's track, keep its previous primary as the lighter curve. Frame 52 was the first near-quiet run since frame 46 (dense load 31–60, sparse 52–55), so 14 rounds and no fallback; it still recorded cycles. Captions: keep new curve labels to about 25 characters, or the `versus` text wraps. The older "Current entrants (after frame 39)" table below is history; this is the current state.

**Session rules from the coordinator (frame 52, keep applying):** every bench.py run holds the shared lock: `nohup flock ~/.cache/nv-bench.lock python3 experiments/verified-opt/bench.py … &` (other agents' gates use it too; wait, never break it). `$!` is then flock's PID, which exits when bench.py does; confirm the child with `ps -o pid,ppid,args --ppid $PID`. Decide the start from the load (prefer 1-minute load below 64; wait up to 3 h, then use the under-load fallback). Never rerun to fish for a better number; rerun only on a pre-declared technical failure (busy CPU at pick, mismatched outputs) and keep both attempts. Report both wall-time and cycles ratios. cycles.py runs alongside bench.py on a second quiet CPU (it does not take the lock). **Launch inside the lock (frame 53):** run quiet_cpu.py after acquiring the lock, or the CPU can be busy again by the time the lock frees (frame 53 lost two attempts at 44% and 20% busy): `nohup flock ~/.cache/nv-bench.lock sh -c 'python3 experiments/verified-opt/quiet_cpu.py && exec python3 experiments/verified-opt/bench.py ENTRANTS dense runs/frameNN-dense --cpu auto --rounds 14' > LOG 2>&1 &`.

**Current lineup.** Every ELF below is static except the "dynamic" secondary curves.

| Side | Label | Path under `.lake/verified-opt/` | sha256 (prefix) | Role |
|---|---|---|---|---|
| dense | `track4-gcc-generic` | `track4/dense` | 99bb6608 | track 4, proved (frame 41) |
| dense | `track3-iter16` | `track3-iter16/dense` | fdc25843 | track 3 primary, dense leader (frame 53) |
| dense | `track3-iter15` | `track3-iter15/dense` | d34f7a0f | lighter |
| dense | `track2-check42` | `track2-check42/external/dense-hybrid` | 6e2002d3 | track 2 primary (frame 52) |
| dense | `track2-check36` | `track2-check36/external/dense-hybrid` | 5879bf89 | lighter |
| dense | `track1-g1` | `track1-g1/dense` | 9be4336b | track 1 primary |
| dense | `track1-p2h` | `track1-p2h/dense` | ba7a2a2c | lighter, dynamic |
| sparse | `track4-gcc-generic` | `track4/sparse` | 867f7cd0 | track 4, proved |
| sparse | `track3-s9` | `track3-s9/sparse` | 49933eab | track 3 primary, sparse leader (frame 52) |
| sparse | `track3-s8` | `track3-s8/sparse` | 781872eb | lighter |
| sparse | `track2-check36` | `track2-check36/sparse-external/sparse-hybrid` | 30e7068e | track 2 primary (frame 51; unchanged by check42) |
| sparse | `track2-check34` | `track2-check34/sparse-external/sparse-hybrid` | 1dbf7173 | lighter |
| sparse | `track1-g1` | `track1-g1/sparse` | c4cc123e | track 1 primary |
| sparse | `track1-unr` | `track1-unr/sparse` | be981fec | lighter, dynamic |

The latest runs are `runs/frame53-dense` and `runs/frame52-sparse` (7 entrants each, 14 rounds, near quiet, cycles.json in each). `entrants-frame53.json` (dense) and `entrants-frame52.json` (sparse) hold the full provenance strings for both sides.

**Latest standings (geomean / total vs track 4).**
- **Dense (frame 53, load 53–73, track 4 14.01 s):** iter 16 3.223× / 4.466× (cycles 3.721× / 4.711×), check42 3.130× / 4.427× (3.583× / 4.674×), iter 15 3.092× / 4.280×, check36 2.569× / 3.472×, G1 2.006× / 2.681×, p2h 1.874× / 2.640× (carried-over within 0.006 of frame 52). Iter 16 vs check42 1.030× / 1.009× (cycles 1.039× / 1.008×): track 3 leads dense again.
- **Dense (frame 52, load 31–60, track 4 14.12 s):** check42 3.136× / 4.401× (cycles 3.583× / 4.673×), iter 15 3.093× / 4.244× (3.550× / 4.504×), iter 12 2.780× / 3.760×, check36 2.572× / 3.460×, G1 2.006× / 2.665×, p2h 1.867× / 2.623×. Carried-over 0.009–0.028 above frame 51 (under load); their pairwise ratio moved only 0.004. Iter 15 vs check42: 0.986× / 0.964× (cycles 0.991× / 0.964×), so track 2 leads dense.
- **Sparse (frame 52, load 52–55, track 4 2.79 s):** s9 1.337× / 1.604× (cycles 1.475× / 1.717×), s8 1.299× / 1.539×, check36 1.253× / 1.508×, check34 1.215× / 1.442×, G1 1.149× / 1.299×, unr 1.002× / 1.253× (carried-over within 0.006 of frame 51). s9 vs check36 1.067× / 1.064× (cycles 1.072× / 1.060×).
- **Dense (frame 51, load 101–246):** iter 12 2.752× / 3.717×, iter 11 2.586× / 3.423×, check36 2.556× / 3.429×, check33 2.515× / 3.382×, G1 1.997× / 2.641×, p2h 1.861× / 2.599× (static carried-over geomeans within 0.003 of frame 49; totals 0.02–0.03 lower).
- **Sparse (frame 51, load 104–149):** s8 1.297× / 1.531×, s7 1.264× / 1.466×, check36 1.250× / 1.497×, check34 1.209× / 1.431×, G1 1.149× / 1.294×, unr 0.986× / 1.239× (carried-over 0.002–0.012 above frame 50; the second attempt agrees on the pairwise ratios to within 0.007).
- **Dense (frame 49, under load):** iter 11 2.588× / 3.457×, check33 2.513× / 3.402×, check32 2.375× / 3.175×, iter 8 2.342× / 3.081×, G1 2.000× / 2.670×, p2h 1.880× / 2.631×, blk 1.384× / 1.834× (carried-over within 0.005 of frame 48).
- **Dense (frame 48, under load):** check32 2.380× / 3.184×, iter 8 2.346× / 3.096×, check30 2.290× / 3.108×, iter 7 2.215× / 2.860×, G1 2.000× / 2.659×, p2h 1.876× / 2.636×, blk 1.377× / 1.826×. Carried-over entrants sit 0.010–0.015 above frame 46 in both attempts (lineup effect; dense ratios against track 4 shift by about 0.01 whenever the lineup changes).
- **Sparse (frame 50, load 115–132):** s8 1.286× / 1.522×, s7 1.258× / 1.467×, check34 1.207× / 1.427×, check31 1.184× / 1.381×, G1 1.141× / 1.289×, unr 0.974× / 1.236× (carried-over within 0.002 of frame 47).
- **Sparse (frame 47, load 182–205):** s7 1.259× / 1.464×, s6 1.241× / 1.425×, check31 1.186× / 1.381×, check29 1.166× / 1.332×, G1 1.142× / 1.293×, unr 0.975× / 1.236×, blk 0.862× / 1.024×.

**Procedure since frame 41.**
- **Rounds:** the coordinator asks for 14 rounds. Keep 7 entrants per side by dropping superseded entrants (allowed), so that 14 rounds stays valid.
- **Load:** dense needs a load below 80 and sparse below 60. Wait up to 30 minutes with a Python loop run under `nohup … &` (shell+awk loops stall at high load):
  ```sh
  nohup python3 -c "
  import time
  for i in range(120):
      l=float(open('/proc/loadavg').read().split()[0])
      if l<60: print('rc=0 load',l,time.strftime('%H:%M'),flush=True); raise SystemExit
      if i%8==0: print(time.strftime('%H:%M'),l,flush=True)
      time.sleep(15)
  print('rc=1 timeout',time.strftime('%H:%M'),flush=True)" > .lake/verified-opt/wait-frameNN-load.log 2>&1 &
  ```
  Watch for `rc=` with a bounded Monitor loop. Otherwise use the fallback: 2× rounds plus `python3 -I .lake/verified-opt/counters/cycles.py ENTRANTS VARIANT OUT.json CPU 3` on a quiet CPU found from `/proc/stat`, copied to `runs/frameNN-*/cycles.json`. Label the frame "run under load" in `plot_note`, the README and the notes.
- **Under load (frame 45):** the dynamically linked entrants (unr, blk, p2h) lose 2–3% in wall-time ratio, while their cycle ratios stay normal. Static entrants reproduce to 0.001. Judge the run by the static carried-over entrants.
- **Scripts:** the frame scripts are `~/bench-scratch/f41-frames.py` … `f53-frames.py`, and the README drafts are `f41.md` … `f53.md` (`f51-frames.py` and `f52-frames.py` do both sides). Copy the latest and edit it. For a one-sided frame, point the other side's run at the previous run (frame 44/45 dense points at `runs/frame43-dense`).
- **Captions:** if a caption runs into the legend, drop a curve's `versus` (frames 44 and 45 dropped check29a's and G1's) or shorten `artifact`.
- **Stale worktrees:** the opt-track2-bm worktree was removed after its ELF was copied, so copy artifacts promptly.

## Frame 53 (done): track 3 dense iteration 16 (dense only)

- **Run:** `runs/frame53-dense` (14 rounds, third attempt; CPU 163, 6.8% busy at pick, load 72.9–53.1, track 4 14.01 s, 15:47–15:56). Two attempts stopped at the pick (CPU 115 at 44%, CPU 118 at 20%); logs `.lake/verified-opt/frame53-dense-busypick{,2}.log`. `cycles.json` (CPU 99, 18% busy, load 74–87; carried-over cycle ratios within 0.004 of frame 52).
- **New:** `track3-iter16` (fdc25843…, static; opt/track3 02760bc6, merge of t3/i16 1dcb4371; check_trust_d16.log 150626/150635/150640, 46846 constants; sparse check_trust_s16.log 264061/264066; from `~/track3-scratch/l11/rb/b-1dcb4371/dense`). Dropped: iter 12. Sparse carried over from frame 52.
- **Key ratios (wall, then cycles; geomean / total):** iter 16 vs check42 1.030× / 1.009×, 1.039× / 1.008×; iter 16 vs iter 15 1.042× / 1.043×, 1.049× / 1.047×.
- **Scripts:** `~/bench-scratch/f53-frames.py`, `f53.md`, `f53-notes.txt`, `f53-cycles.txt`, `f53-plotnote.txt`.

## Frame 52 (done): track 3 dense iteration 15, track 2 check42 (dense) and track 3 sparse iteration 9

- **Runs:** `runs/frame52-dense` (14 rounds, no wait needed; CPU 44, 4.0% busy before and 12.9% after, load 30.8–59.7, track 4 14.12 s) and `runs/frame52-sparse` (14 rounds; CPU 114, 7.7% before and 7.9% after, load 52.3–55.4, track 4 2.79 s). `cycles.json` in both (dense CPU 65, sparse CPU 61, run alongside bench.py). No run repeated.
- **New:** `track3-iter15` (d34f7a0f…, static; opt/track3 f06305cc; check_trust_d15.log 145647/145656/145661, 45594 constants; from `~/track3-scratch/l11/rb/b-46ef0a91/dense`), `track2-check42` dense (6e2002d3…, static; opt/track2 e824a4dc, clean check.sh at a183b8a1; t2-check42.log 286991-2/361786/362098, 1019421 constants; log, SHA256SUMS and asm.json copied to `.lake/verified-opt/track2-check42/`) and `track3-s9` (49933eab…, static; opt/track3 70260596; check_trust_s9.log 256902/256920/256925, 78182 constants; from `~/track3-scratch/l11/rb/b-e04edfb3/sparse`). Dropped: dense iter 11, check33; sparse s7.
- **Key ratios (wall, then cycles; geomean / total):** iter 15 vs iter 12 1.113× / 1.129×, 1.138× / 1.139×; check42 vs check36 1.219× / 1.272×, 1.264× / 1.294×; iter 15 vs check42 0.986× / 0.964×, 0.991× / 0.964×; s9 vs s8 1.030× / 1.043×, 1.038× / 1.051×; s9 vs check36 (sparse) 1.067× / 1.064×, 1.072× / 1.060×.
- **Scripts:** `~/bench-scratch/f52-frames.py`, `f52.md`, `f52-notes.txt`, `f52-cycles.txt`, `f52-plotnote.txt`.

## Frame 51 (done): track 3 dense iteration 12 and track 2 check36 (both sides)

- **Runs:** `runs/frame51-dense` (28 rounds after a 30-minute wait at load 96–160; CPU 52, 2% busy before and 12% after, load 101–246, track 4 14.58 s; static carried-over geomeans within 0.003 of frame 49) and `runs/frame51-sparse` (28 rounds after a 30-minute wait at load 94–700; CPU 71, 5.6% busy before and 6.6% after, load 104–149, track 4 2.96 s; carried-over 0.002–0.012 above frame 50, cycles also up 0.002–0.007). `runs/frame51-sparse-second` (CPU 65, 31% busy before, 70% after, load 166–195) agrees on the pairwise ratios to within 0.007; kept, not drawn. `cycles.json` in both primaries (dense CPU 75, sparse CPU 47).
- **New:** `track3-iter12` (fa61e9f9…, static; opt/track3 d14ddbcc; check_trust_d12.log 131680/131689/131694) and `track2-check36` dense 5879bf89… and sparse 30e7068e… (static; opt/track2 970e96d0, check36 commit 5dfae722; t2-check36.log 276857-8/351518/351545; log, SHA256SUMS and asm.json copied to `.lake/verified-opt/track2-check36/`). Dropped: dense iter 8, check32, blk; sparse check31.
- **Key ratios (wall, then cycles; geomean / total):** iter 12 vs iter 11 1.064× / 1.086×, 1.077× / 1.095×; check36 vs check33 1.016× / 1.014×, 1.022× / 1.014×; iter 12 vs check36 1.077× / 1.084×, 1.098× / 1.089×; check36 vs check34 (sparse) 1.034× / 1.046×, 1.051× / 1.055×; s8 vs check36 (sparse) 1.037× / 1.023×, 1.032× / 1.009×.
- **Scripts:** `~/bench-scratch/f51-frames.py`, `f51.md`, `f51-notes.txt`, `f51-cycles.txt`, `f51-plotnote.txt`.

## Frame 50 (done): track 2 check34 and track 3 sparse iteration 8 (sparse only)

- **Run:** `runs/frame50-sparse` (28 rounds after a 30-minute wait at load 100–176; CPU 39, 0% busy before, 0.5% after, load 115–119, track 4 2.95 s; carried-over entrants within 0.002 of frame 47), `cycles.json` (CPU 70, run alongside bench.py; carried-over within 0.006).
- **New:** `track2-check34` (1dbf7173…, static; opt/track2 ca478454; t2-check34.log 274128/348552/348576; log, SHA256SUMS and sidecars copied to `.lake/verified-opt/track2-check34/`) and `track3-s8` (781872eb…, static; opt/track3 844a43e5, receipt ae91f19e; check_trust_s8.log 239459/239477/239482; source `~/track3-scratch/l11/rb/b-ae91f19e/sparse`). Dropped from sparse: s6, check29, blk (blk's curve is now dense only).
- **Key ratios:** s8 vs s7 1.022× / 1.038× wall, 1.036× / 1.049× cycles; check34 vs check31 1.019× / 1.034× wall, 1.037× / 1.041× cycles; s8 vs check34 1.065× / 1.066× wall, 1.088× / 1.066× cycles (track 3 leads sparse).
- **Scripts:** `~/bench-scratch/f50-frames.py` (derived from f47), `f50.md`, `f50-notes.txt`, `f50-cycles.txt`, `f50-plotnote.txt`.

## Frame 49 (done): track 2 check33 and track 3 dense iteration 11 (dense only)

- **Run:** `runs/frame49-dense` (32 rounds, CPU 115, 1% busy before, 18% after, load 140–145, track 4 15.26 s; carried-over entrants within 0.005 of frame 48), `cycles.json` (CPU 112).
- **New:** `track2-check33` (44668f13…; opt/track2 e3f1b946, TRUST/SHA 2ce9b93a; t2-check33.log 273268-9/347600/347622; log and SHA256SUMS copied to `.lake/verified-opt/track2-check33/`; asm.json identical to check32's) and `track3-iter11` (e34b4a48…; opt/track3 999fb5b9; check_trust_d11.log 130648/130657/130662). Dropped: iter 7, check30.
- **Key ratios:** iter 11 vs iter 8 1.105× / 1.122× wall, 1.137× / 1.130× cycles; check33 vs check32 1.058× / 1.071× wall, 1.066× / 1.077× cycles; iter 11 vs check33 1.030× / 1.016× wall, 1.041× / 1.012× cycles (track 3 leads dense).
- **Scripts:** `~/bench-scratch/f49-frames.py` (derived from f48 by string replacement), `f49.md`, `f49-notes.txt`, `f49-cycles.txt`, `f49-plotnote.txt`.

## Frame 48 (done): track 2 check32 and track 3 dense iteration 8 (dense only)

- **Runs:** `runs/frame48-dense` (32 rounds, CPU 75, 13% busy before and 62% after, load 149–204, track 4 15.58 s; primary) and `runs/frame48-dense-first` (CPU 181 98% busy before, track 4 14.71 s; agrees to within 0.007 on every ratio; kept). `cycles.json` (CPU 82) in the primary. The load reached 568 during the wait.
- **New:** `track2-check32` (be314ffa…; opt/track2 1ed7f47e; t2-check32.log 270094-5/344426/344449, copied with SHA256SUMS to `.lake/verified-opt/track2-check32/`) and `track3-iter8` (bac6ab7b…; opt/track3 59ddab68; check_trust_d8.log 126032/126041/126046). Dropped: check29a.
- **Supporting run:** `runs/frame48q-dense` (16 rounds after the restart, load 31 rising to 147, track 4 15.80 s; agrees to within 0.013; not drawn). A quiet sparse reference was skipped (no window).
- **Key ratios:** check32 vs check30 1.039× / 1.024× wall, 1.051× / 1.023× cycles; iter 8 vs iter 7 1.059× / 1.083× wall, 1.068× / 1.083× cycles; check32 vs iter 8 1.014× / 1.028× wall, 1.025× / 1.037× cycles.

## Frame 47 (done): track 2 check31 and track 3 sparse iteration 7 (sparse only)

- **Runs:** `runs/frame47-sparse` (32 rounds, CPU 13, load 205–182, track 4 3.34 s; primary; statics 0.001–0.010 below frame 46) and `runs/frame47-sparse-first` (CPU 48 100% busy after, track 4 3.67 s, totals about 0.02 high; kept, not used). `cycles.json` (CPU 105) in the primary.
- **New:** `track2-check31` (740105ab…; opt/track2 d947290d; t2-check31.log 269617/343870/343892, copied with SHA256SUMS to `.lake/verified-opt/track2-check31/` because the c31 worktree is being removed) and `track3-s7` (73ddc63f…; opt/track3 5630db70; check_trust_s7.log 233203/233221/233226). Dropped: s5.
- **Key ratios:** s7 vs s6 1.014× / 1.027× wall, 1.020× / 1.031× cycles; check31 vs check29 1.017× / 1.037× wall, 1.019× / 1.045× cycles.
- **Frame 46 correction:** check30's TRUST/SHA256SUMS commit is opt/track2 1cb63e11 (coordinator); fixed in frames.json, README and entrants-frame46.json.

## Frame 46 (done): track 2 check30 (dense) and track 3 sparse iteration 6

- **Runs:** `runs/frame46-dense` (14 rounds, CPU 13, load 65–53, track 4 13.97 s; primary), `runs/frame46-dense-first` (28 rounds under load, track 4 14.43 s; agrees to within 0.002), `runs/frame46-dense-slow` (28 rounds, CPU 188, track 4 19.07 s, ratios about 2.5% high; outlier, not used), `runs/frame46-sparse` (28 rounds under load 122–136, track 4 3.29 s; static carried-over entrants within 0.002 of frame 45). Each primary run has `cycles.json`.
- **New:** `track2-check30` (f912bc8d…; code fd5ead36, TRUST/SHA256SUMS at opt/track2 1cb63e11; t2-check30.log 269209/343464/343486) and `track3-s6` (e9c5befa…; opt/track3 8716b492; check_trust_s6.log 225649/225667/225672). Dropped: check28, s4, check29a sparse.
- **Key ratios:** check30 vs check29a 1.072× / 1.105× wall, 1.081× / 1.107× cycles; s6 vs s5 1.016× / 1.033× wall, 1.023× / 1.039× cycles.
- **Scripts:** `~/bench-scratch/f46-frames.py`, `f46.md`, `f46-notes.txt`, `f46-cycles.txt`, `f46-plotnote.txt`; cycle ratios via `python3 -I ~/bench-scratch/cyc.py CYCLES.json [new:old ...]`. Cycles can run on a second quiet CPU while bench.py runs.

## Frame 45 (done): track 2 check29 and track 3 sparse iteration 5 (sparse only)

- **Run:** `runs/frame45-sparse` (8 entrants, 32 rounds, under-load fallback, load 110–143, track 4 3.00 s, cycles.json). New: `track2-check29` (42a4ad84…; 0eddecab, 517d788f; t2-check29.log 267759/342012/342034) and `track3-s5` (ddb03f2d…; 1765e31b; check_trust_s5.log 223731/223749/223754). Dropped: s3 and check27a.

## Frame 44 (done): track 3 sparse iteration 4 (sparse only)

- **New entrant:** `track3-s4` (`.lake/verified-opt/track3-s4/sparse`, 3a6f8182…; opt/track3 1d95ff52; cheapautom leaf; check_trust_s4.log 223811/223829/223835). s3 is now a lighter curve.
- **Run:** `runs/frame44-sparse` (8 entrants, 32 rounds, under-load fallback at load 148–256, track 4 3.16 s, cycles.json). The carried-over ratios are within 0.004 of frame 43. Frame 44's dense side points at `runs/frame43-dense`.
- **Sparse standings (geomean / total vs track 4):** s4 1.196× / 1.339×, s3 1.167× / 1.293×, G1 1.146× / 1.293×, check29a 1.132× / 1.232×.

## Frame 43 (done): track 2 check29a, static on both sides

- **New entrant:** `track2-check29a` (dense `.lake/verified-opt/track2-check29a/external/dense-hybrid` 34daf98b…, sparse `…/sparse-external/sparse-hybrid` 124df858…; 15510c9e, TRUST and SHA256SUMS at opt/track2 314a9da2; t2-check29a.log 341382/341388/341393/341415). These are check28's and check27a's objects relinked static on G1's runtime. Check28 and check27a stay as lighter "dynamic" curves.
- **Link modes:** tracks 1 (G1), 2 (check29a), 3 and 4 are static. Track 2 was dynamic through check28, which frame 40's README had wrong (now corrected).
- **Lineup (7 per side, 14 rounds):** dense: track 4, blk, G1, p2h, iter 7, check28, check29a. Sparse: track 4, blk, G1, unr, s3, check27a, check29a.
- **Runs:** `runs/frame43-dense` (load 76–99, track 4 13.95 s) and `runs/frame43-sparse` (load 62–104, track 4 2.80 s), both 14 rounds and near quiet, with no cycles record.
- **Standings (geomean / total vs track 4):** dense: iter 7 2.214× / 2.862×, check29a 2.139× / 2.819×, G1 2.003× / 2.676×. Sparse: s3 1.168× / 1.299×, G1 1.148× / 1.299×, check29a 1.133× / 1.236×.
- **Expected next:** track 3 sparse iteration 4 (pair it against s3, G1 and check29a).

## Frame 42 (done): track 2 check28 (dense) and track 3 sparse iteration 3

- **New entrants:** `track2-check28` (`.lake/verified-opt/track2-check28/external/dense-hybrid`, 0dafe4ff…; 482d0501 on opt/track2-int, merged into opt/track2 as 23686a9c; refine_core in asm). The committed `experiments/hybrid/SHA256SUMS` lists it from 4601aeef, the commit after the merge. Expected next: check29a (track 2 static, both sides) and track 3 sparse iteration 4. `track3-s3` (`.lake/verified-opt/track3-s3/sparse`, 699e780f…; opt/track3 646b5169; verified nv_read/nv_write).
- **Lineup (7 entrants per side, 14 rounds valid):** dense: track 4, blk, G1, p2h, iter 7, check27, check28. Sparse: track 4, blk, G1, unr, check27a, s2, s3. G0, the interim build, iter 6 and s0 were dropped.
- **Runs:** `runs/frame42-dense` (14 rounds, started at load 76, track 4 14.28 s) and `runs/frame42-sparse` (28 rounds, under-load fallback, load 112–145, track 4 2.93 s), plus `cycles.json` in each (CPU 84).
- **Standings (wall vs track 4, geomean / total):** dense: iter 7 2.211× / 2.851×, check28 2.007× / 2.755×, G1 1.997× / 2.656×. Sparse: s3 1.167× / 1.293×, G1 1.146× / 1.295×, s2 1.145× / 1.257×.

## Frame 41 (done): track 1 G1 and track 3 dense iteration 7, run under load

- **New entrants:** `track1-g1` (`.lake/verified-opt/track1-g1/{dense,sparse}`, dense 9be4336b…, sparse c4cc123e…; opt/track1-g1 38e4a8fd; static freestanding link like track 4; coordinator-verified) is now track 1's **primary** line on both sides. p2h (dense) and unr (sparse) stay as lighter secondary curves. `track3-iter7` (`.lake/verified-opt/track3-iter7/dense`, a105feec…; opt/track3 43f0ec5b; check_trust7.log 125966, 125975–125981) is the track 3 dense leader. G0 and the interim build are still in the runs but not drawn.
- **Runs:** `runs/frame41-dense` (9 entrants, 36 rounds), `runs/frame41-dense-first` (18 rounds, agrees to within 0.007), `runs/frame41-sparse` (8 entrants, 32 rounds), plus `cycles.json` in each (ucount, min of 3, CPU 85). The host stayed above 100 except for a brief dip to 74, so the 2× fallback applied. With 9 and 8 entrants the base round counts are 18 and 16, not 14.
- **Standings (wall vs track 4, geomean / total):** dense: iter 7 2.204× / 2.846×, iter 6 2.105× / 2.718×, G1 1.991× / 2.649×, check27 1.956× / 2.663×, p2h 1.878× / 2.618×. Sparse: G1 1.145× / 1.294×, s2 1.142× / 1.255×, unr 1.007× / 1.250×, check27a 0.993× / 1.191×.
- **Wait-loop note:** at load 600 a shell `while … awk …` load wait logged only a few lines in 10 minutes because process spawning stalled. A Python loop that reads `/proc/loadavg` (`.lake/verified-opt/wait-frame41-load2.log`) is more reliable.
- **Track 4 dense proved:** the coordinator confirmed it (`check_trust7.log` line 125967, `Track4.Final.dense_elf_correct`). From frame 41, frames.json has a single track 4 curve with `proved: true` and colour `#8c8c8c` on both sides. Earlier frames keep "proof pending" for dense.
- **G1 provenance:** built at c709b863, branch head 38e4a8fd; guard log opt-track1-tly `.lake/g1/guard-g1.log` (EXIT 0), receipt `.lake/guard-g1/receipt.json`. G1 has no trust check of its own because its Lean side is p2h's (`.lake/l6/trustB.log`, 36436 constants, EXIT 0).
- **Expected next:** check28 from track 2 and further G1-based track 1 builds.

## Practical notes (frames 24–36)

- **Shell:** the shell is zsh. `$c:c/harness/...` is parsed as a zsh modifier, so write `${c}:c/...`.
- **Waiting:** foreground commands are moved to the background after about 180 s. Start long waits with `run_in_background`, writing to a log under `.lake/verified-opt/`, and watch that log with a bounded Monitor loop that greps it for `rc=`.
- **Busy host:** when the load average is above about 100, `quiet_cpu.py` alone was not enough (frame 29). Wait until `/proc/loadavg` is below 80 first.
- **Curves:** a curve's `versus` entrant must be in that frame's run, or `animate.py` fails with a NoneType format error.
- **Drafts:** README drafts go in `~/bench-scratch/fNN.md` and are spliced in before `### Corpus`.
- **PID slip (frame 31):** I repeated the frame-22 mistake once, writing `quiet_cpu.py && nohup bench.py … &`. I found bench.py's PID with `ps -eo pid,ppid,args | grep '[b]ench.py …'`, which showed PPID 1 and no other copy. Keep the two commands separate.
- **Load waits:** in frames 35–36 the load average reached about 430, and waiting for it to fall below 80 took about 30 minutes. Run the wait loop in the background with a `rc=` line, and poll it with short foreground waits that print only the last line.
- **No bc:** `bc` is not installed. Compare load averages with `awk` or Python, or the wait loop never breaks (frame 37's first load wait ran to its timeout).
- **Track 4 sparse proved (frame 38):** in frames.json the track 4 curve is split per variant; the sparse copy has `proved: true` and colour `#8c8c8c`. Dense track 4 was proof pending until frame 41.
- **Sparse load (frame 38):** at load 76–78 the sparse run was about 10% slow and its ratios against track 4 were about 2% low. Below 60 it reproduced frame 35. For sparse, wait for a load below 60.
- **Context (frame 36 handoff):** the frame-36 agent stopped at about 225k tokens, as asked. The next agent should start fresh from this note. Expected next is track 3 iteration 6 (CT3) as frame 37, dense, against iter 5, check25 and track 4. The frame-37 entrants file has not been written.
