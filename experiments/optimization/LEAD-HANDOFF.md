# Track 1 lead handoff

Updated by the sixth track-1 lead (third of the gcc era), 2026-12-14. Nothing pushed.

## State after G1 (lead 7)

- G1 is accepted by main. The static freestanding ELFs are track 1's primary entrant:
  - `opt-track1-tly/.lake/guard-g1/static/dense` `9be4336b…7de2`;
  - `…/static/sparse` `c4cc123e…85a1`.

  The guard still builds and checks the dynamic ELFs (`guard-g1/{dense,sparse}`, equal to
  p2h). Guard log `.lake/g1/guard-g1.log`, EXIT 0. TRACK1.md "Static freestanding link
  (milestone G1)" has the runtime (`c/harness/start.S`, `c/harness/nv_rt.c`), the trust note,
  the docs/trust.md wording and the measurements. The wall-time gain over dynamic is sparse
  1.031 / 1.128 and dense 1.013 / 1.058; cycles are flat.
- From now on, the base for every candidate is `guard-g1/static/<v>`. Compare candidates as
  `OUT/static/<v>` (build_gcc.py always writes both).
- opt/track1 = opt/track1-g1 + 5c4cb6e4/4d9f8607 (G0 malloc wording corrected: under glibc a
  NULL in the harness is unspecified; under G1 every allocation failure exits 2).
  `opt-track1-tly` is on branch opt/track1-g1 (38e4a8fd), which holds the accepted build.
- Fresh user-cycle profile of the static ELFs, `.lake/g1/prof-{sparse,dense}.log` (2 rounds,
  `counters/profile.py`; psample is now built at `opt-track1-tly/.lake/psample`; set TMPDIR to
  `.lake/g1/tmp`, since profile.py uses tempfile). Mcycles per round, track 1 vs track 4:
  - sparse 1180 vs 1414: refine_sg 642 (54%), nv_read_ints 121 (10%), targetcell_sg 106 (9%),
    nv_put_ints 71 (6%), sortints 45, memset 28 (2.4%, gcc-emitted, mostly zalloc's fill),
    isautom_sg 26, nv_flush 24, sortindirect 24, distvals 23, cheapautom_sg 16.
  - dense 2362 vs 5688: refine 1606 (68%), targetcell 271 (11%), isautom 149, nv_read 124,
    main 64, permset 46, memset 18.
  - Track 1 is ahead of track 4 in user cycles on both sides. Frame 40's sparse 1.015x wall vs
    track 4 was start-up, which G1 removes. Sparse's remaining rivals are tracks 2 and 3 (frame
    40 sparse totals: track3-s2 2.42 s, track1-unr 2.45, track2 2.53).
- Not tried (budget): any new C candidate. The I/O loops (16% of sparse) are bound by
  CompCert volatile byte loads (one event per byte), so speeding them needs an I/O-model
  change. A faster memset (`rep stos`) would break main's rule that memset/memcpy are plain
  loops, and is worth at most about 1-2% sparse.

## State after p2h (lead 6)

- Accepted build: `opt-track1-tly/.lake/guard-p2h/{dense,sparse}`, dense `ba7a2a2c…7531`,
  sparse `be981fec…0001` (sparse unchanged since unr). p2h is dense 1.051 / 1.041 cycles over
  guard-unr (guarded ELF, 5 rounds, `opt-track1-tly/.lake/l6/c5-p2h-guard-dense.log`), so dense
  is about 1.38x G0. Logs: `opt-track1-tly/.lake/l6/{trustA,trustA2,trustB,guard-p2h}.log`, all
  EXIT 0, axioms [propext, Quot.sound, Classical.choice]. Reported to main.
- opt/track1 (in `~/track1-scratch/wt-docs`) has merged opt/track1-perm (ecfd6aa7):
  - 742c9c3a: `LabInj` (lab injective) reaches dense refine's nontrivial pass
    (`Refine/Perm.lean`; Perm conjunct in `Refine.refineSpec`, carried in the main loop by
    `labInj_refineStep`).
  - e3d10eb6: dense `GraphOk` is now row symmetry (`Refine.GSymm`), seeded by `rowsOf_symm G`
    in Top/Nauty.lean, carried in dense `SearchAt.symm`.
  - bc606295: p2h, the pair test reads rows v1/v2 at bit `lab[i]` (symmetry), unconditionally
    (injectivity). Rows are set inside the pair branch because the proof's head temporaries
    always include `set1` (window branch); hoisting them (p2) would need per-mode temporaries.
- Worktree `opt-track1-tly` is detached at opt/track1 and holds the accepted build: keep it
  until a later accepted build supersedes it. `opt-track1-trv` holds guard-unr (the previous
  base). opt/track1-msc (fb9ae23f) is shelved, unmerged.
- Measured and not taken this round (TRACK1): bestcell member-wise bc1-3 and column bc4; msc
  k6 (1.043 with the guard drop, but msc's own part is about 1.019 and costs 3-5 days of
  proofs); column-wise small splitters p3/p4; triple splitter t4 (0.996). t3 shows that reading
  `lab[split1+k]` mid-pass is wrong (the splitter cell can split during the pass).
- Ideas not yet tried: with `GSymm`/`LabInj` now available, any dense change relying on
  symmetric rows or distinct lab is provable; sparse remains random-load bound (refine_sg_hits,
  the CELLSTART init loop ~9% of refine_sg, sortints 6%, nv_put_ints 7.5%). Foreground tool
  calls are now limited to about 120 s: keep waits under 100 s.

## State after round 2 under gcc (L5)

- opt/track1 has popc, trv, tly, iso, bcr and unr (`-funroll-loops`). TRACK1.md "Round 2
  under gcc" has the table: commits, check_trust/guard logs, ELF shas, 5-round counts.
  Current accepted ELFs: `opt-track1-trv/.lake/guard-unr/{dense,sparse}` (dense
  `a3a1f779…08fb`, sparse `be981fec…0001`). Dense is about 1.31x G0 in cycles, sparse about
  1.07x.
- Worktrees (each with its own `.lake` copy, about 19 GB): `opt-track1-trv` (branches
  trv/tt/all/unr; the one with the accepted build), `opt-track1-tly` (now opt/track1-msc),
  `opt-track1-iso`, `opt-track1-bcr` (finished; can be removed with `git worktree remove`
  after their branches are merged, which they are). `opt-track1` is on opt/track1-popc and
  holds the explore builds `.lake/l5/x-*` and logs. opt/track1 itself is checked out in
  `~/track1-scratch/wt-docs` (no .lake): merge there with `--ff-only` or plain merges.
- Explore loop: `~/track1-scratch/l5/cand.sh NAME VARIANTS ROUNDS BASEDIR UNIT=PATH...`
  (builds with the current flags, then counts.py vs BASEDIR). Sources in `~/track1-scratch/l5/`;
  `base2.c`/`sbase2.c` are the accepted naugraph/nausparse.
- msc (opt/track1-msc fb9ae23f, not taken): counting a small splitter member by member
  (`split2 - split1 < wn`, shl test) measured dense 1.028 / 1.022 vs guard-unr, but it is not
  provable as is: refine's precondition (`StOk`/`LabOk`) does not make `lab` injective, and the
  spec counts `worksetOf` (a set), so a repeated member would be counted twice. Proving it would
  need a "lab is a permutation" invariant through the whole search. The pair-test shl part
  alone is about +0.6%. Other ideas measured this round and dropped are in TRACK1.
- **Next task (approved by main): lab-permutation scoping is done; the measurement is not.**
  - The fact already exists. HexGraphIso proves `lab` is a permutation of 0..n-1 for every
    search state (`SearchOk.reach : CellsReach G st.lab`, Nauty/Invariant/Refine.lean:1059;
    `isPerm_of_cellsReach` :63), and refine permutes within cells (`RefInv.perm`,
    `refine_refInv`, Spec/Achieved.lean:183, 571-618). Track 1 carries it as `SInv.labSurj`
    (Proofs/Search/State.lean:355, 577); dispatch `refineSpec` already requires
    `lab.toList.Perm (List.range n)` (Dispatch/Spec.lean:350) and dispatch `targetcellSpec`
    has `labSurj` (:386). It is **dropped at Dispatch/Dense.lean:423 (`dense_refineFn`, the
    trailing `_`) and :381 (`dense_targetcell`)**, so `Refine.refineSpec`
    (Refine/Satisfies.lean:51) sees only `LabOk`. Sparse already has it. Tracks 3/4's
    `RefineContract` omits it, but their `SInv`/`PartOk` carry `labSurj` (could be added at
    Docall.lean:89).
  - Sites: Perm conjunct in `Refine.refineSpec` and refine1's spec, seeded in
    `refine_satisfies_of`; pass the `_` at Dense.lean:423; `perm_range_of_surj` at
    Search/Node/Doref.lean:271 (copy about 8 lines because of imports); carry it in refine's
    main-loop invariant (Step/LinkLoop, `perm_refineStep`) and give it to `NontrivialPass`.
    For bestcell: Dense.lean:381 and the targetcell/bestcell pre. Nothing in Statement/ changes.
  - Estimate: threading 150-250 lines, 0.5-1 day (new Refine/Perm.lean with
    `perm_refineStep`, `nodup_of_perm`, `cardInter_worksetOf_nodup` generalising
    `cardInter_pair`). msc's member count proof 500-800 lines, 2-4 days, plus about 200 because
    msc reads `lab[split1..split2]` mid-pass (needs `cellsPerm` vs the step-start lab,
    `refInv_nontrivialCell`). Total for msc 3-5 days.
  - Unlocks: msc (k5: 1.028 / 1.022 vs guard-unr, 5 rounds); dropping `v2 != v1` at refine's
    pair test (k6); bestcell member-wise split test for cells of size >= 3 (`0 < count < k`).
  - **Measurement plan** (explore only, `~/track1-scratch/l5/cand.sh NAME dense 3|5
    opt-track1-trv/.lake/guard-unr UNIT=...`): sources already written in `~/track1-scratch/l5/`:
    `k6.c` (k5 without the `v2 != v1` guard), `bc1.c`/`bc2.c`/`bc3.c` (bestcell member-wise
    for non-pair cells of size < 8 / < 4 / any; built from base2.c). Their explore builds were
    started by L5 at handoff (`opt-track1/.lake/l5/x-{bc1,bc2,bc3,k6}.log`; check EXIT 0 or
    rebuild, `rm -rf` the x-dir first). Then combine the best bc with k6 and count 5 rounds.
  - **Go/no-go:** go only if msc + bestcell-member reach about 1.05x dense cycles over
    guard-unr; otherwise shelve and record. If go: **thread the invariant as its own proved
    commit first** (check_trust EXIT 0, no C/JSON/ELF change), then the counting changes.
- Lessons: store-to-load chains through memory (`++bucket[x]` on repeated x) were the biggest
  gcc-era wins (tly 1.13, bcr 1.03); look for more of those first. Branch-free variants and
  loop unswitching lost under gcc. Dense remaining profile: trivial partition 26%
  (mispredict-bound), nontrivial counts 34%, targetcell 12% (row loads), isautom 7%.


## Track 1 now (the user's ruling of 2026-12-14)

- Track 1 is C that is proved through CompCert4Lean's C semantics (Clight, after SimplExpr and
  SimplLocals), run as **gcc-compiled C**. The CompCert backend is not part of the story.
  TRACK1.md "gcc runtime (milestone G0)" has the theorems, flags, guard and trust note.
- Top statement: `NautyVerified/Statement/Source.lean`, the six `*_source_*` theorems.
  `scripts/check_trust.sh` checks them plus the `link_eq`/`clight_eq`/`locals_eq` equations.
- The backend chain is frozen at local tag `track1-blk-backend` (5a02aae0), and its modules are
  no longer imported by `NautyVerified.lean` (2070 jobs instead of 3104). Never regenerate
  RTL snapshots or allocation certificates for track 1. TRACK1.md has the record.
- Guard for every accepted build: `python3 -I scripts/build_gcc.py OUT --check`.
  - It runs the frontend on all ten units and requires the Csyntax to equal the committed
    JSON.
  - It applies the `_Float` filter, the layout asserts (from `scripts/layout_dump.lean`, run
    by `lake env lean`, or pass `--layout FILE`) and `scripts/lint_order.py`.
  - It compiles with gcc 11.5 and `c/gcc_flags.sh`, then checks 149 corpus + 52 fixture
    outputs.
  - For outputs and status against the proved blk CompCert ELFs, use
    `.lake/g0/cmp/cmp.sh` (214 inputs in `.lake/io-inputs`).
- G0 ELFs (accepted by main, in frame 40): dense `.lake/g0/gcc-g0b/dense` `f39db43c…2def2c`,
  sparse `.lake/g0/gcc-g0b/sparse` `c1938f06…90dd8`. The bar is 1.02× over the previous gcc
  build (counts.py cycles).
- Pipeline for a C change now:
  1. Add a rewrite to `experiments/optimization/c_source.py` and write `c/opt/<unit>.c` from
     `candidate_source`.
  2. Regenerate the JSON: `build_gcc.py X --source unit=c/opt/unit.c`, then copy
     `X/pre/unit.raw.json`, normalised (sort_keys, compact, trailing newline), to
     `c/csyntax/`. Check that `names`/`fresh`/composites are unchanged and only the intended
     definitions differ: keeping every global referenced keeps all ids and blocks.
  3. Fix the proofs, then run `scripts/check_trust.sh`, then `build_gcc.py --check`.
- Open with the coordinator:
  - decision 10 (Clight vs Csem, the user's);
  - frame 40's link-effect numbers. If static and freestanding linking is worth at least
    1.02×, a G0' with track 4's start/allocator/shim may follow; wait for main.
- In flight: the popc proof sub-agent, on branch `opt/track1-popc` in this worktree. The
  worktree is checked out on that branch, and the sub-agent is its only Lean builder. When
  it reports check_trust EXIT 0:
  1. run the guard on that branch;
  2. take counts vs gcc-g0b (5 rounds);
  3. merge into opt/track1;
  4. report to main.
  `~/track1-scratch/wt-docs` is a docs-only worktree of opt/track1 (no .lake).
- Next ideas, from the "Round after G0" table in TRACK1:
  - tp1 (shift ISELEMENT) bundled with something else;
  - the big gap is refine against track 3 (1.52×), mostly the partition loop and count
    loops. Port t3 ideas as C: the shl-to-sign membership test, keeping lab[c1] in a
    register, CT3's cell ends in count[c+1] (track 1 already has `cellend`), and t3's
    targetcell pair cells.
  - Sparse is level with track 2.

## Earlier state (CompCert era, kept for reference)


- Latest winners (guard tag `ce`):
  - dense: `cellend` (3511d22 source, proofs 5e26dc1..6c00f21). ELF `.lake/guard-ce-dense/dense`,
    sha256 `2fbb62aa…3436`; cycles 1.095 / 1.070 vs `guard-br-dense`.
  - sparse: `bcprune` (26ebd35, proofs dcc25e9..198c4c4). ELF `.lake/guard-ce-sparse/sparse`,
    `9efadae9…9984`; cycles 1.063 / 1.080 vs `guard-br-sparse`.
  - TRACK1 "Round after bcrep" has the details. Both are reported to the coordinator.
- `c_guard.py` defaults: `--candidate cellend`, `--sparse bcprune`. `.lake/sg/regen.py` regenerates
  both units from `candidate_source` / `sparse_candidate_source`.
- Allocator heuristic (loop-depth weights): prototyped in `experiments/optimization/rap/`. It is
  under threshold (cycles ~1.00 dense, ~1.007 sparse), so it is dropped. The certificate-cost
  notes are in TRACK1.
- `chexit` (cheapautom early exit, both variants) is proved and guarded (tag `chx`): sparse
  `faae1029…939f`, 1.033 / 1.023 cycles vs ce; dense `24a4eb4b…f623`, 1.009 / 1.006. Reported. It
  is now the default in `c_guard.py` (`--candidate chexit`, `--sparse chexit`).
- `guards.sh` also writes `.lake/guard-TAG-axioms.log`, with the axioms of every theorem in
  `scripts/check_trust.lean`'s list. The coordinator asked for this.
- `opt-track1-axce` (a detached worktree at 254e75e with a copy of `.lake`, about 18 GB) only
  exists to produce `.lake/axioms-ce.log`. It can be removed with `git worktree remove`.
- Block-shim I/O is done: proved and guarded under tag `blk`, and reported to the coordinator.
  - ELFs: sparse `2d20e199…4770`, dense `8881f667…b140`. Cycles vs chx: sparse 1.120 / 1.130,
    dense 1.016 / 1.030.
  - The TRACK1 section "Block-shim I/O" has the theorems, the trusted-file diff and the logs.
  - New end-to-end theorems: `*_shim_calls_ok` and `*_reference_exists`.
    `.lake/tools/axioms_e2e.lean` lists all 15.
  - The shim calls go through `Statement.SysOK`. The proof contracts are in
    `Proofs/IO/Block.lean`.
  - Harness proofs: `Proofs/Harness/*` (dense `main_ok`) and `Proofs/SparseHarness/*`
    (`sparse_main_ok`).
  - C units now live in `c/harness/{nv_io,dense_main,sparse_main,io_stdio}.c`.
  - Key-table pinning is deferred, as agreed with the coordinator.
    - Why it costs: an extending link sets `fresh = baseKeys + 1` (Link.lean, trusted). Extending
      `denseStock` therefore renumbers every function's SimplExpr temporaries, which
      regenerates every snapshot and certificate.
    - When to do it: only alongside a change that regenerates everything anyway.
    - Meanwhile, keep the harness units first in `c_link`, so a candidate's new keys come last.
  - Round after blk (TRACK1): CompCert vs gcc -O2 is 1.108× dense and 1.190× sparse. Six
    source candidates were measured (I/O formatting, sort threshold, branch-free isautom,
    long indices); none beat 1.01, and the results are in TRACK1. The source-level gap list is
    exhausted. What remains is code generation (no LICM, spills, sign extensions). The next
    step is the coordinator's call: a compiler-level change (LICM or a better allocator inside
    CompCert4Lean, both large) or stop track 1 here.
- Lesson: never run two sub-agents' builds in one tree while one has uncommitted changes in
  shared modules. Use a separate worktree, or keep the work in progress off the shared tree.
  Heavy builds take `mkdir .lake/heavy.lock`. `.lake/p2/cmp.sh` writes fixed files: run one at a
  time. In zsh, `set -- $var` does not split words, and an unmatched glob aborts the line.
- Sub-agents must report to the lead, not to the coordinator.

## Rules (from the coordinator, still in force)

- Commit small steps to `opt/track1`; never push. Logs stay under `.lake/`.
- Never `pkill`/`pgrep`; kill only a recorded PID. One waiter per job; foreground waits at most
  170 s (`timeout 165 sh -c 'until …; do sleep 5; done' && …`; check success before reading a
  log — stale logs were misread twice).
- No `/dev/zero`, no filesystem-wide find. At most 6 sub-agents, reporting to the lead.
- opt-bench corpus read-only; `perf_event_paranoid` stays 2; CompCert stays at `.lake/CompCert`.
- Judge with `counters/counts.py` (instructions, cycles, user time) paired against the current
  guarded ELF; prove only wins of at least 1.02× total; report theorem/guard output, ELF path and
  sha256, commit, counts. No report .md files except `TRACK1.md` sections (and this handoff).
- Guards: `.lake/tools/guards.sh TAG` only (refuses to overwrite; logs read-only). c_guard runs
  `lake build`: do not edit sources while a guard runs.

## Pipeline for a C change

1. Rewrite in `experiments/optimization/c_source.py`; measure first with
   `V=dense B=guard-br-dense/dense sh .lake/sg/exv.sh NAME` (NAME.c in `.lake/sg`, fresh name).
2. `python3 .lake/sg/regen.py`; write `c/opt/*.c` from `candidate_source(Path(...))`; check JSON
   `names`/`fresh` unchanged.
3. `.lake/tools/lbg.sh rtl NautyVerified.Build.DenseRTL NautyVerified.Build.SparseRTL`, then
   `lake env lean scripts/snapshot_rtl.lean`.
4. Syntax (`body_eq` is `kernel_rfl`) and proofs; `lake build` the touched modules (not
   `lake env lean` for modules whose deps changed: stale oleans).
5. `.lake/tools/lbg.sh fin NautyVerified.Statement.Final NautyVerified.Statement.SparseFinal`.
6. Commit, `guards.sh TAG`, `.lake/p2/cmp.sh`, counts (5 rounds).

## Remaining gap (CompCert vs gcc -O2, Mcycles, at bcpair/sgscan)

Dense total 32218 vs 28202; refine + refine_trivial 22719 vs 20846; bestcell 3777 vs 2485
(before bcrep); isautom 3104 vs 2642. Sparse total 10882 vs 9001; refine_sg group 5669 vs
4685; bestcell_sg group 1838 vs 1483; nv_write 938 vs 678. Source-level candidates on refine,
refine_trivial and the sparse helpers all lost or were neutral (TRACK1 "Round after bcpair").
The hot loops spill loop-invariant values (`level`, `ptn`, `gptr`, `n`, `lab`) to the stack.

## Next lever: register-allocation heuristic (investigated, not prototyped)

Findings, checked in the sources:

- `CompCert4Lean/Backend/Allocation.lean`: `transf_function cfg oracle f` runs
  `regalloc oracle f` (`RegallocOracle := RTL.function → res LTL.function`) and then the
  verified validator `check_function`; output is accepted only if the validator passes.
- `Driver/Compiler.lean`: `transf_c_program_correct` / `_match` take `regallocOracle` as a
  universally quantified argument (`intro cfg selectionOracle inlineCfg regallocOracle …`). So
  the semantic theorem holds for any oracle.
- This repo fixes the oracle in `NautyVerified/Build/Compile.lean`:
  `Build.compile = transf_c_program config (selectionFor config) inlining
  (Allocator.regalloc config .empty) …`. `Statement.Compiled tp` is
  `Build.compile … = .ok tp`, and `densenauty_compiles_and_is_correct` mentions `Build.compile`;
  `densenauty_compiled_binary_correct` is about the fixed asm only. Precedent: the selection
  oracle is already a repo definition (`Build/DenseSelection.lean`, `selector`).
- The certificates (`Build/DenseAllocation/*`, `SparseAllocationCertificate.lean`) prove
  `regalloc config .empty f = .OK tgt` by replaying that allocator's run (liveness worklists,
  coloring `workEq.steps`), plus `validator_accepts`. They are tied to the allocator's
  algorithm, not only to its result.
- Heuristic: `CompCert4Lean/Allocator/Analyses.lean` `instructionCosts` charges every
  op/load/store/cond use 10 (moves 1) with no loop-depth weighting; `Coloring.lean` spills by
  cost/degree². This is the flat CompCert 3.17 `Regalloc.ml` cost, matching the observed spills.

Design options (trust unchanged in all: validator and compile theorem untouched; only the
untrusted oracle argument changes, and `Build.compile` would name the new oracle):

1. Weighted allocator in the repo: a copy of `CompCert4Lean.Allocator` (renamed namespace) whose
   `instructionCosts` multiplies by `8^depth` of the instruction's block (natural-loop depth from
   the XTL CFG, back edges by a DFS). `Build.compile` uses it. Certificates must be regenerated
   for its run; check whether the certificate generator is generic in the cost function first.
2. Table oracle: compute allocations offline with any allocator; the oracle returns the stored
   LTL for each RTL function (else falls back to `Allocator.regalloc`). `regalloc_eq` becomes a
   lookup/decidable-equality proof; `validator_accepts` as now. Simplest proofs, larger
   statement-side definition.

Suggested prototype (not started): copy the Allocator files into `.lake/rap/`, rename the
namespace, add depth weights, and build ELFs with a custom Explore program calling
`transf_c_program` with the new oracle (explore.py already supports a custom compile function,
`passCompileJson`). Count spills per function (`--allocator-report`, or count
`(%rsp)` loads in refine, refine_trivial, bestcell, refine_sg in the `.s`), then cycles via
counts.py against `guard-br-*`.

## Lessons

- CompCert has no LICM: hoist invariant loads/arithmetic by hand (bcrep's win), but each
  extra live value can cost more than it saves (rt3, bh8).
- Branch-free selects lose badly here (tb1: 0.73).
- `simp only [cop]` does not reduce long shifts; prove `sem_binary_operation .Oshr (Vlong x)
  tulong (Vlong y) tulong m = some (Vlong (shru x y))` by unfolding `sem_shift` and
  `classify_shift` (see `PairB.wp_testB`).
- Give implicit `c`/`x` explicitly to eval lemmas whose hypotheses are `by omega`; otherwise
  they unify with the wrong temp (Rows `eval_sw`).
