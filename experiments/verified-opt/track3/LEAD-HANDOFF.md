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
| 4 | `f4c0817b002111a808e931e002f34a7bf325b858c1c345d6084ceff3119c0f3b` | t3_refa 0x40a3c0 (refine slot; grows naugraph's blocks on the first call, then jumps to t3_refine) | passed, 38398 (`check_trust4.log`) | 1.0064 / 1.0155 (`~/track3-scratch/ra/counts-1.json`) |
| 5 | `8f340347897e2d475ea5514425d4d66208d31df003d1c18c486de579cf83e198` | t3_refine T1 (bottom-tested partition and scans); targetcell 0x40a040, isautom 0x40a340, refa 0x40a400 | passed, 38474 (`check_trust5.log`) | 1.147 / 1.129 (`~/track3-scratch/r5/counts-1.json`) |

- Iterations 2 and 3 were accepted by the coordinator, and iteration 2 is in the benchmark.
- Iteration 4's check_trust passed (38398 constants, standard axioms) and was reported to the coordinator, who benchmarks 3 and 4 together. **First action now:** land iteration 5 (§4).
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

## 4. Running / next work (fourth lead, 2026-12-13, updated late)

- **Iteration 5 proved** (8f340347, check_trust5 38474 constants), reported.
- **Iteration 6 = CT3, merged into opt/track3** (merge 6ea285fc, receipt 9db5228b, design note `lead/iter6-design.md`).
  - ELF `ef354d36faaabc78967b85ee731303a1dc2f2975c1d4afeb551a7f31d695fb80` (frame `ef354d36`). outcheck 149/149, decoder 0 (10480 instructions), randtest 3x120 identical, counts vs 8f340347 cycles 1.133 / 1.120, instructions 1.129 / 1.123 (`~/track3-scratch/c3/counts-4.json`).
  - CP found the first CT3 (33294b63) false against RefineContract (`active` may hold a non-start; `~/track3-scratch/cp/ce/Cex.lean`); fixed in 88143072: the count load only at a cell start, else the scan. RefineContract unchanged.
  - Proof structure: old Model/Pure* untouched; `ModelCE.lean` (E functions), `SegsE.lean` (frozen E segment statements; CT and CN proved `SegTCellE'`/`SegNCellKE` with an added `cell1 < 2^31`), `PureE*.lean` (simulation to the old model: `run_refineE`, `InvE`, `invE_*`), composition in ContractLoop/Fast/Contract.
  - **check_trust6 passed**: 39110 constants, standard axioms (`~/track3-scratch/logs/check_trust6.log`); TRUST row 6. Statement diff vs a7c25255 checked empty.
  - **CM re-running the full-coverage trace check** of ef354d36 against the fixed ModelCE (sha prefix 6b287c37), worktree `~/track3-scratch/wt-cm`, `cmlean`; first CT3 model was 2586/2586 on all verdicts. Remove wt-cm and cmlean when it reports.
- **Profile of iteration 6** (`~/track3-scratch/c3/perf-c3b.data`, `c3/prof/refine-bylabel-b.txt`): t3_refine 65.6%, t3_targetcell 13.1%, t3_isautom 12.6%, cheapautom 2.0%, permset 1.8%, nv_read 1.3%, nv_write 1.1%. In t3_refine: count loop (`.Ln_bump` 16, `.Ln_word` 14, `.Ln_elem` 10, `.Ln_counted` 4.5) about 45%, partition (`.Lt_test` 18, `.Lt_out` 11) 29%.
- Measured and rejected: isautom sign-bit test (1.0014 / 1.0028, branch t3/m2). Remaining candidates are all small: RP's v6-style count loop (pair counts and bmin/bmax in registers, about +2% over CT3, about 1.4k proof lines); targetcell `.Ltc_P` (42% of targetcell, maybe 1%). The trivial pass cannot walk neighbours instead of cells: lab order inside cells is observable in the output.
- Rejected earlier: track 2's "ends" path, nextelement inlining.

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
