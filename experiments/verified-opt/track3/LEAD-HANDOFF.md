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

## 4. Running / next work (fourth lead, 2026-12-13)

- **Iteration 5 landed and proved** (merge 3a7fe02e, receipt 45a0166b, TRUST row 8456c588); reported to the coordinator.
- **Iteration 6 = CT3, in progress.** Design `lead/iter6-design.md` on branch `t3/c3`.
  - Asm frozen: `t3/c3` 33294b63, ELF `~/track3-scratch/c3/build-1/dense` sha `3867c9a3fccfaf7b6cbd8ecc7b895bd3b80e49c98b19178d301ed5f5597b1a33`. t3_refine 1901 bytes, nothing else moves. outcheck 149/149, decoder 0, randtest 3x120 identical, counts vs 8f340347 cycles 1.129 / 1.122 (`c3/counts-2.json`).
  - Model frozen: `Fn/T3Refine/ModelCE.lean` (agent CM, `t3/cm`), `*E` functions next to the unchanged Model.lean. Trace check of the CT3 ELF: 149 files, 127608 calls, 2586 records; Hex, `run`, `runE` and EndInv-at-every-head all 2586/2586 agree, 0 not run (`~/track3-scratch/cm/sweep1`, checker `track3/tools/tracecheck`, fast path proved equal: `runG_eq`, `runChk_eq`).
  - Kraken side: agent CK (`t3/ck`) did L0, T3Prog, the index remap (`~/track3-scratch/ck/remapCT3.py`) and froze the E segment statements `Fn/T3Refine/SegsE.lean` (a14f702e). Integration branch: `t3/ck` (worktree `~/track3-scratch/wt-ck`), contains t3/cm.
  - Running from a14f702e, each in `~/track3-scratch/wt-<x>` + `<x>lean`: CP (PureE*: run_refineE, InvE API, by simulation to the old model), CI (SegInitE, SegStartE, SegSplit2E), CT (SegTCellE, SegTrivE), CN (SegNcHeadE, SegNCellE, SegNtE). Common brief `~/track3-scratch/c3/common-brief.txt`.
  - Then: merge all into t3/ck, composition (ContractLoop/Fast/Contract with loopE/runE/InvE), Harness.Entry, then merge t3/ck into opt/track3, build.sh (sha 3867c9a3), receipt, layout-iter6.txt, check_trust6.log.
- **Profile of CT3** (`~/track3-scratch/c3/perf-c3.data`, `c3/prof/*-bylabel.txt`): t3_refine 65.9%, t3_targetcell 13.1%, t3_isautom 12.8%, permset 1.7%, cheapautom 1.7%, nv_read 1.2%, nv_write 1.1%. Inside t3_refine: trivial partition `.Lt_test`+`.Lt_out` 34%, count loop (`.Ln_bump` 15, `.Ln_word` 13, `.Ln_elem` 9, `.Ln_counted` 4, `.Ln_enext` 3) 45%, init 5%. isautom: 93% in `.Lia_bits` (16 instructions per edge; the decoder has no `bt r,r`, only `bts/btc imm`).
- Rejected after measurement: track 2's "ends" path, nextelement inlining, pair-mode register counts (see RP).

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
