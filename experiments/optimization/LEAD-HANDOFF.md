# Track 1 lead handoff

Written by the track-1 lead at the coordinator's request (context budget), on branch
`opt/track1` in `/local/home/kmorrsn/nauty-verified.worktrees/opt-track1`. Nothing pushed.

## State

- Latest winner: `bcrep` (3f3fa77, proof; bc21a04, TRACK1 section). Dense guard
  `.lake/guard-br-dense/dense` sha256 `5b36681e…7c88`, sparse `.lake/guard-br-sparse/sparse`
  `63b70ffd…5332` (= sgscan). Counts vs `guard-bp-dense`, 5 rounds: cycles 1.028 / 1.021.
- `c_guard.py` defaults: `--candidate bcrep`, `--sparse sgscan`. `c_source.candidate_source =
  bestcell_rep_source`. `.lake/sg/regen.py` regenerates naugraph with `bestcell_rep_source`.
- Working tree clean apart from untracked `VERIFIED-OPTIMIZATION-PLAN.md` (not ours).
- Open decisions: none.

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
