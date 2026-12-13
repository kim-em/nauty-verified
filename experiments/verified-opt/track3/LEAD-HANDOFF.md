# Track 3 lead handoff (dense)

Written by the third track-3 lead on 2026-12-13, after iterations 2 and 3 (proved) and 4 (full
check running at handoff). Worktree `/local/home/kmorrsn/nauty-verified.worktrees/opt-track3`,
branch `opt/track3`. Never push. Read `ARCHITECTURE.md`, `TRUST.md`, `lead/BRIEF.md` and
`lead/iter2-design.md` first. The coordinator owns `VERIFIED-OPTIMIZATION-PLAN.md`.

## 1. State

| it | ELF sha (frame `.lake/verified-opt/track3/frames/<sha8>/dense`) | routine | check_trust | cycles vs previous (total / paired geomean) |
|---|---|---|---|---|
| 1 | `dd34893a…` | t3_refine 0x4098c0 | passed, 35355 constants (`~/track3-scratch/logs/check_trust1.log`) | 1.624 / 1.530 vs it 0 |
| 2 | `c6b654f9…` | t3_targetcell 0x40a000 | passed, 37540 (`check_trust2.log`) | 1.272 / 1.123 (`~/track3-scratch/lead/counts-c6b654f9.json`) |
| 3 | `fabe1075…` | t3_isautom 0x40a300 | passed, 37977 (`check_trust3.log`) | 1.031 / 1.032 (`counts-fabe1075.json`) |
| 4 | `f4c0817b002111a808e931e002f34a7bf325b858c1c345d6084ceff3119c0f3b` | t3_refa 0x40a3c0 (refine slot; grows naugraph's blocks on the first call, then jumps to t3_refine) | **running at handoff**: `~/track3-scratch/logs/check_trust4.log`, PID in `check_trust4.pid` (started at `eb334360`) | 1.0064 / 1.0155 (`~/track3-scratch/ra/counts-1.json`) |

- Iterations 2 and 3 were accepted by the coordinator, and iteration 2 is in the benchmark.
- The coordinator wants to hear when iteration 4's check_trust passes, then benchmarks 3 and 4 together. **First action:** read the tail of `check_trust4.log`. If it passes:
  - add the TRUST row (as for iterations 2 and 3);
  - commit;
  - report to the coordinator: ELF path/sha, log, constant count and axioms, 149/149 (checked at `cb2050e0`), counts as above, and the empty `git diff a7c25255 -- '…/Track4/Statement*' '…/Track4/Final'`. The coordinator requires that diff to be empty in every iteration report.
- Every iteration so far: outcheck 149/149, decoder check 0 disagreements, random differential tests identical.

## 2. Iteration loop used here (worked well; reuse)

1. Design file with a reference C (`lead/iter2-design.md`) that the asm implements exactly and the model mirrors loop by loop.
2. In parallel:
   - asm agent (own git worktree under `~/track3-scratch/wt-*`, own branch);
   - model+tracer+pure agent (new files in W, scratch project from `lead/mkscratch.sh`);
   - plumbing agent (own worktree for shared-file edits): rule-2 step A with the old routine instantiated, guard composition, State/Segs statements.
3. Freeze the asm: merge its branch; regenerate L0 into W (`gen_dense.py` into a scratch dir, diff chunk sections, copy in); rebuild the template (`cd ~/track3-scratch/tmpl && lake build <modules>`) so new scratch projects start built.
4. Merge the plumbing; freeze `Prog/State/Segs`; then one agent per Seg group, then a composition agent (entry/exit/hfast/Contract) that delivers the switch as a diff file.
5. Apply the switch; `build.sh`; copy `build.json` to `receipt.json` and `layout.txt` to `layout-iterN.txt`; run `check_trust.sh` (about 2 h on this loaded host) with a new log name; TRUST row; report.

Tools:
- `~/track3-scratch/lead3/check_decoder_to.sh ELF DIR` is a decoder check with a private work dir.
- `~/track3-scratch/lead3/tc/tcstats.c` is a ptrace census of targetcell calls.
- `~/track3-scratch/lead3/runall.sh` runs the corpus for perf.

Placement rule: each new routine is preceded by its own `t3_padN` symbol (`.p2align 6`), so the previous routine's chunk never gains padding. F order now:
- t3_refine 0x4098c0;
- t3_pad0;
- t3_targetcell 0x40a000;
- t3_pad1;
- t3_isautom 0x40a300;
- t3_pad2;
- t3_refa 0x40a3c0..0x40a505;
- t3_free (filler to 0x40ce15).

## 3. Rule-2 shape after iteration 4

- `Lib/NautyState.lean`: `isautomA 0x40a300`, `refineA 0x40a3c0`, `targetcellA 0x40a000`.
- `Lib/Target.lean`: `targetcellContractAt entry`; `targetcellContract` is its instance at the old `denseTargetcell`.
- `Fn/Targetcell.lean`: `dense_targetcellA_spec` is the one instantiation (t3 spec with the old one as `hold`). `dense_maketargetcell_spec`, which ChooseCall uses, is built from it.
- `Lib/Dispatch.lean`: `denseDispatch` takes the isautom contract as an argument. `Fn/DenseDispatch.lean` nests refine as `dense_t3_refa_spec (dense_t3_refine_spec (old refine))`.
- `Fn/Search/Othernode/AutoProcL.lean` uses `dense_t3_isautom_spec`.

## 4. Running / next work

- **Iteration 5 = "T1": R5 finished; merged and built, NOT yet landed.** RP's bottom-tested partition and the four ptn scans are now applied to t3_refine in place, with its proofs repaired.
  - R5 branch `t3/r5` (commit `e4f94927`), handoff `lead/handoffs/R5-refine-t1.md`.
  - Merged into side worktree `~/track3-scratch/wt-it5`, branch `t3/it5`, merge commit `594d367b` (parent `f03715cb`). Its build gives ELF sha `8f340347897e2d475ea5514425d4d66208d31df003d1c18c486de579cf83e198` (also `~/track3-scratch/r5/build-3/dense`).
  - t3_refine grew by 0x40, so later routines moved: targetcell 0x40a040, isautom 0x40a340, refa 0x40a400.
  - Checks: outcheck 149/149, decoder 0 disagreements, 360 random graphs identical. Counts vs f4c0817b: cycles 1.147 / 1.129, instructions 1.048 / 1.041.
  - **To land, only after check_trust4 finishes:**
    1. merge `t3/it5` into opt/track3;
    2. `build.sh` and check the sha is 8f340347;
    3. run outcheck and the decoder check;
    4. copy receipt.json and write layout-iter5.txt;
    5. commit;
    6. run `check_trust.sh` with the log `check_trust5.log`;
    7. add the TRUST row and report.
- **Iteration 6 = cellend-in-count, RP's "CT3"** (approved by the coordinator).
  - Each nonsingleton cell keeps its end in `count[c+1]`; no new memory, and t3_refa unchanged. 1.299× / 1.261× vs fabe1075 including T1.
  - It changes Model.lean and the pure layer (`run_refine`).
  - **Coordinator requirement:** trace-check the new model before freezing it, covering ALL trace files this time (longer timeouts or a sampled subset), and report the coverage precisely. The iteration-1 tracer is `~/track3-scratch/p1/rtrace` and the checker `~/track3-scratch/p1lean`.
- Rejected after measurement:
  - track 2's "ends" path (0 gain: pair mode already covers 2-member splitters);
  - nextelement inlining (0.4%);
  - pair-mode register counts (1–2% for a 1.4k-line rework).

## 5. Pitfalls met in iterations 2–4 (add to the agent handoffs')

- Published Seg statements were wrong twice again:
  - `SegSdone` had no `nnt` bound (corrected `SegS'`/`SegSdone'`);
  - `Fx` asked for 2^47 end bounds on g/lab/ptn that the contract can't give (fields dropped in the switch).
  Tell block agents to prove corrected statements under new names and report.
- RA2: `nautilBit` vs `bitTbl` (0x40dba0) — check rodata table addresses.
- A side-branch L0 (e.g. t3/ik's) makes `Fn/Harness/Entry.piece_split` fail until all slot literals match the ELF's `.data`; that is expected until merged.
- `gen_dense.py` needs `decoder-check/.lake` (symlink W's into a new worktree).
- Never edit sources in W while check_trust is building there; prepare merges in a side worktree (`~/track3-scratch/wt-it4` pattern).
- Agents with long kstep proofs: hypotheses of the form "eventually reaches X" in context break kstep (IK: wrap them in a structure).

## 6. Worktrees and branches (local only, never pushed)

`~/track3-scratch/wt-{ta,tk0,ia,it3,ik,ra,it4,rp,r5,tk1}`, all merged except rp (measure-only) and r5 (running). They can be removed after iteration 5 lands (`git worktree remove`).
