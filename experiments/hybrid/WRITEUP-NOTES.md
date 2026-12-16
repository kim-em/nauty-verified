# Track 2 (hybrid) write-up notes

These are notes for the experiment's write-up. They are not a trust document: [TRUST.md](TRUST.md) and what `check.sh`
reports are authoritative, and these notes cite them. The state described is check42, the last dense check.
Dense ELF `6e2002d3…`, sparse ELF `30e7068e…` (sparse is unchanged since check36).

## 1. What track 2 is

nauty's C is compiled by CompCert4Lean and verified end to end at the CompCert level. A set of hot routines is
replaced by hand-written x86-64 asm leaves, each proved under Kraken's x86-64 semantics to realize a footprint
specification that the C side's proof relies on.

Dense replaces these routines:
- `nextelement`, `refine_cells`, `refine_trivial`, `refine_core`;
- `bestcell_core`, `isautom_core`, `permset_core`;
- `cheapautom`, `nv_put_core`.

Sparse replaces `nextelement`, `refine_sg_pure`, `bestcell_sg_core`, `isautom_sg_core`, `cheapautom_sg` and `nv_put_core`.

The end-to-end theorems are `NautyVerified.Hybrid.densenauty_track2` and
`NautyVerified.Hybrid.Sparse.sparsenauty_track2`, together with their `_correct`, `_shim_calls_ok` and
`_reference_exists` companions. `check.sh` prints their axioms: `propext`, `Classical.choice` and `Quot.sound` only.

## 2. Trust base (TRUST.md, "Named environment models", E1-E7)

- **E1, the Lean kernel.** Since check42 this includes the olean cache's soundness argument. The final write-up build
  is one uncached run, so it does not depend on the cache.
- **E2, CompCert4Lean.** This covers CompCert's C frontend semantics and memory model, and CompCert4Lean's x86-64 Asm
  semantics, expansion and printer. All of nauty's C in the track-2 ELFs is compiled by CompCert4Lean. This
  includes the generated `c/opt/dense_main.c` and `c/opt/naugraph.c` (track 1's `cellsbp` C configuration). No nauty
  C is compiled by gcc.
- **E3, the system assembler and linker** (`cc`, GNU binutils). They must produce an ELF whose behaviour is a behaviour
  of the CompCert Asm program, with the external calls realized at the native ABI. They also handle the 64-byte
  function alignment. The dispatch-table entries for `cheapautom`/`cheapautom_sg` are checked
  (`dispatch_entries.py`), not trusted.
- **E4, the static freestanding runtime.** This is track 1's G1 `c/harness/start.S`, `nv_rt.c` and `nv_sys.h`, pinned by
  sha and checked by `link.py`. It covers the Linux syscalls `read`, `write`, `mmap` and `exit_group`, and the kernel's
  ELF loader.
  - The runtime is small, unverified, trusted code, built with the system compiler using G1's flags.
  - It is the only C in the ELFs not compiled by CompCert4Lean. It contains no nauty code.
- **E5, Kraken.** Kraken's x86-64 instruction semantics and decoder are used at pin `7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21`,
  **unpatched**.
  - `check.sh` compiles the proofs against `git archive` of that commit (tree `6c720dbb…`); only the project's
    `lean-toolchain` is copied in.
  - Track 3 differs: its trusted tree is the pin plus track 4's patches.
  - Every operand form outside the pinned asm test suite has an exact-form test, run natively and under Intel
    SDE 10.13.1 on a runner built from the pinned tree (`sde/`, `run-pin.log`, `run-t40-pin.log`). Section 6 covers
    upstreaming these tests.
- **E6, extraction.** The routines' bytes are extracted from the linked ELF (`extract.py`, `layout.py`, `rc_programs.py`),
  and the decoded programs are checked by `rfl` against the proved programs. Each check adds negative tests: a moved
  symbol, flipped gap bytes, and a corrupted instruction in each new loop, each rejected by the scripts or by the Lean
  kernel. The results are in TRUST.md, with logs under `.lake/t2-cl/E35/`..`E42/` (opt-track2).
- **E7, the ABI realization model** (`Abi.lean`, about 60 lines). It states what happens at a CompCert call of a replaced
  routine: native state at the callee satisfies `AtCall` for some placement, and from `AtReturn` the program continues
  as CompCert Asm does. Track 1 makes the same assumption implicitly at every libc call.

CPU requirements are in TRUST.md's CPU paragraphs:
- dense needs POPCNT, LZCNT (ABM), AVX, BMI1 and BMI2;
- on a CPU without LZCNT, `lzcnt` decodes as `bsr` and gives a different result.

For comparison only: track 1 has a gcc-compiled variant (the user's ruling of 2026-12-14: track 1 trusts gcc at run time).
Track 2 does not use it.

## 3. Proof-caught bugs

In each case the outputs and the 149-instance corpus (and the 214 replayed graphs) were already correct. Only the proof
found the problem.

1. **Track 2, check31, sparse hit loops (S1's a8).** An odd degree was counted with `incl %ecx`, and the loop closed with
   `subl $2; jg`. For d = 2^31-1 the count reaches 0x80000000, so the signed `jg` exits after one neighbour. The frozen
   spec allows such a d, so the proof could not be finished.
   - Fix: `jg` -> `ja` (same layout); the gain was unchanged.
   - Lesson: use unsigned back-edge tests for counts, and do not weaken a spec to fit the asm.
2. **Track 2, check34, `nv_put_core`.** Two loop exits compared raw native pointers with `jb`/`ja`. This is wrong when a
   block wraps at 2^64, and Abi placements are arbitrary 64-bit addresses: for example `rsi = &a[n] = 0` exits early.
   - Fix: asm only (`js` on a bounded difference, `jne` on an exact-step pointer), with no weakening of Abi.
   - Rule since then: never compare native pointers with ordered conditions in a Kraken leaf.
3. **Track 3, it14, `t3_iaex` phase 2A** (the algorithm track 2 later ported as check42's ia2). The loop exited on an
   ordered pointer compare.
   - Counterexample: M = 2, n = 128, perm swaps 64 and 65, the only edge is {0,64}, g = 2^64-16. The loop exits early
     and returns TRUE where isautom is FALSE.
   - Fixed by comparing the row index. Track 2's ia2 brief carried the rule: index-only bounds, re-checked after
     every stride.
4. **Track 3, sparse it9, `t3s_cheapautom2`.** When the 8-lane block skip landed exactly on i = n (for example n = 8 with a
   discrete partition), it read `ptn[n]` out of bounds and could return a wrong result.
   - Fixed by an index bound check after the stride.
   - Rule: re-check the bound after every stride.

Related cases where the proof forced an asm or contract change before any test could fail (LEAD-HANDOFF "Lessons"):
- `leal` -> `leaq` in the shellsort gap, and `jae` -> `je` on `hcl + 4i` (32-bit or pointer wrap on unbounded inputs);
- a contract (`RunHex`) that was false at n = 0, because `Dom` requires 0 < n.

Before freezing, checking the models against traces found:
- `elen` is never set by the harness;
- hits and numcells wrap at i32;
- the queue and sort-stack depth bounds;
- `lab` must be injective in `Dom`.

## 4. The I/O model

- Input bytes exist only as volatile-load events in `Footprint.Sem`'s world (`inStep`). The input buffer `nv_inbuf` is
  not ordinary memory that an external routine could read.
  - So an asm leaf cannot read `nv_inbuf`, and every I/O speedup in track 2 is C, compiled by CompCert4Lean through
    `c_source`/`c_guard`.
  - Examples: check36's `nv_read` fast path, check39's `nv_read_edges` in the generated `c/opt/dense_main.c`, and
    `nv_put_ints`, which converts numbers in the private buffer `nv_pis` via `nv_put_core` and then copies them to
    `nv_outbuf` by volatile byte stores.
  - Their I/O conditions are proved as named lemmas, for example `NautyVerified/Proofs/Harness/EdgesConditions.lean`:
    `edges_loads`, `edges_syscalls`, `edges_no_store_inbuf`.
- On DP6's profile, I/O is the largest remaining gap to track 3: about 1.3% of cycles, in `nv_read_edges` and `nv_put`.
  Two things would let asm do this work:
  - a buffer I/O model, in which the filled input chunk is ordinary readable memory (with a footprint) after each
    `nv_sysread`;
  - Kraken support for `mulhi`, so that `nv_put` can produce two digits per division. A SWAR reader would also need
    SWAR lemmas without `bv_decide`.
- **The buffer I/O model is future work.**

### What the final run rebuilt and what it inherited

The final run was uncached: `NOCACHE=1 L16/bin/cleanrun.sh` at a29d15e5, log `opt-track2/.lake/t2-final.log`, EXIT 0
(l.362668). It ran in a fresh detached worktree with an empty porcelain, but it is not a from-scratch build. Log line 6
records that `.lake/build` and `.lake/packages` were reflinked from the dev tree (opt-track2), and `.lake/CompCert`
from opt-track2. Loading an `.olean` does not re-run the kernel on its proofs (TRUST.md), so the run splits into two
parts.

- **Elaborated fresh in this run:**
  - The Kraken pin, built from `git archive 7e805ea8` in the work directory (no reflink).
  - `check.sh`'s main module loop, with no olean cache. This covers the Decode/Programs modules generated from the ELFs
    and the copied hybrid proof modules, through `Audit`.
  - The final trust check, `#print axioms` over 1019421 constants.
  - Every lake target the reflinked build did not hold up to date. The log has 1475 `Built` lines.
- **Inherited through the reflink:** lake targets that were already up to date in the reflinked `.lake/build` and
  `.lake/packages` (CompCert4Lean and the other packages, and the project's lake targets such as
  `NautyVerified.Statement.Final`). These appear as 1191 `Replayed` lines. Their `.olean` files were loaded, not
  re-checked by the kernel in this run.

The remaining step for a fully independent build is a from-scratch run with no reflink: an empty `.lake`, Lake's
artifact cache disabled, and the olean cache off.

## 5. Measurement caveats

- All speed numbers come from one host, an AMD EPYC 9R14 (Zen 4), using `counts.py` cycles (total ratio and paired
  geomean over 149 instances).
  - Gates are at least 1.02 on both measures at 3 link alignments (+0, a 16-byte pad, a 48-byte pad).
  - A gate needs 10 rounds when any measure is below 1.03.
  - Since the sixteenth lead, every gate and benchmark runs under the shared bench lock and starts at 1-min load
    below 64, with the load recorded.
- **check40 is Zen 4-only evidence.** check40's `refine_core` and `bestcell_core` zero memory with VEX.256 `vmovdqu
  %ymm0` stores, with no `vzeroupper`.
  - This does not affect results: the upper halves are ordinary architectural state in Kraken and on hardware, and
    every later vector instruction is VEX.
  - It can affect speed. Zen 4 has no penalty for dirty upper ymm state. On Intel CPUs that penalise non-VEX SSE with
    dirty upper state, the C after these routines may run slower, with the same output (TRUST.md CPU paragraph).
  - check40's gain (1.0258/1.0224 on the re-gate) was measured only on Zen 4.
- psample throttles at a period of 2M or less without reporting it. DP-series profiles use a period of at least 4M and
  report THROTTLE 0 and LOST 0.

## 6. Plateau evidence (DP6, `.lake/t2-cl/DP6/REPORT.txt` under opt-track2)

- **Premise.** Track 2 check42 dense (`6e2002d3`) vs track 3 it15 dense (`d34f7a0f`), counts.py, 3 rounds, identical
  outputs: 0.9604 total / 0.9841 geomean (load 59.7 at start, 55.2 at end).
  - Track 3 runs 4.1% more cycles; at check41 the gap was 2.2%.
  - Where track 3 is cheaper, its wins add up to 266 Mcyc, 2.5% of track 2's total.
- **Screens.** None reached the 1.02 gate, so no gate was run:
  - fr4 (isautom phase-2 refinement): 1.0040/1.0061;
  - np (refine_trivial without the pair path): 0.9995/0.9991;
  - track 3's trivial cell-end layout: bounded by the profile at 0.4-1.2%. It would be a posp contract change across
    57 Lean files, so it was not built.
  - Every count line is in `DP6/results.txt`.
- **Remaining levers.** Each is below the gate on its own, and each is a contract or C change:
  - refine_core's per-call O(n) zeroing: 1.1%;
  - the C I/O (`nv_read_edges`, `nv_put`): about 1.3%;
  - a port of track 3's out-step run `t3_rout`: at most 1.4%, mixed by family.
- **Track 3's next candidate.** it16 MT2 reworks cells and targetcell, where track 2 already wins, so nothing ports.
- Sparse has been parked since SP1: the best four-leaf package gave 1.011-1.019.

## 7. Upstreaming

The exact-form tests in `sde/` cover operand forms the pinned Kraken suite does not test exactly:
- `inc` (the pinned suite has none at all);
- 32-bit `cmovcc` with REX;
- `subl r32,r32` with REX.R/REX.B;
- REX.X `lea` and SIB stores;
- the VEX.256 `vmovdqu` ymm store.

A patch adding them to Kraken's `Kraken/X64/Test/asm`, prepared against upstream main, is in `sde/upstream/` (see the
README there). Nothing has been submitted.
