# Track 4 lead handoff (dense done; sparse in progress, see section 0)

Written by the dense lead on 2026-12-13. The dense end-to-end theorem `Track4.Final.dense_elf_correct`
is proved with no premises; see TRUST.md. This file is for the next lead, who does sparse.

## 0. Sparse status (written by the sparse lead, 2026-12-13; read this first)

Sparse is in progress on branch opt/track4. Keep `Track4.Final.dense_*` and the dense `Fn/`, `Lib/`
files untouched (track 3 reuses them); all sparse work is under `proof/Track4/Sparse/` (L0),
`proof/Track4/Lib/SparseDispatch.lean` (contracts), `proof/Track4/Sp/` (namespace `Track4.Sp.*`)
and `proof/Track4/Final/Sparse.lean`. Read `lead/BRIEF-SPARSE.md` and `lead/SPARSE-DESIGN.md` next.

**Lead workflow.** Agents append `<agent>: <path> builds, no sorry` to
`~/track4-scratch/lead/sparse/ready.log`; the lead tails it (Monitor, 30 min, re-arm) and commits
each line with `lead/commit.sh "msg" paths…` (run from the track4 dir; refuses any file containing
the word "sorry", so commit prose-only mentions with git directly). `lead/impcheck.py <track4 dir>`
checks every committed module's imports are committed. Before committing a file, check it doesn't
import a module with another agent's uncommitted interface edits (commit those together).
Roster: `~/track4-scratch/lead/sparse/agents.txt`. Handoffs: `~/track4-scratch/lead/handoffs/HANDOFF-sp-*.txt`.
Scratch per agent via `lead/mkscratch2.sh <name>` (`SEED=<other scratch>` reuses its oleans).
At most 6 agents; every brief keeps the no-pgrep/pkill rule (`pkill -f` matches every session on
the machine), own-PID/marker waits, scratch under ~/track4-scratch, and the kstep tips.
Waits must be bounded (`end=$((SECONDS+N)); until grep -q '^EXIT' log || [ $SECONDS -ge $end ]; do sleep 10; done`)
and the sentinel must start a line: `cmd > log 2>&1; rc=$?; echo >> log; echo "EXIT $rc" >> log` (capture `$?` first: after a bare `echo` it is 0) (an EXIT appended after a
partial line once left six unbounded `until grep -q '^EXIT'` loops waiting forever; main stopped them).

**Interface changes made (allowed by main: Statement.lean, the sparse end-to-end statement and
every dense file stay textually unchanged; verified by `git diff 3e2d47c` on those paths):**
refine_sg `Rep.ptnSmall`, `RepE`; `PassIn.s40`, `PassIn.code15` (longcode < 2^15), `PassIn.start`
(split is a cell start); `DistIn` rdx/rbx/g/s30; `DynBlock16` for work4 (≥ 16) + `Fixed.b4lo`;
lab bounds `4 ≤ pl ∧ pl + 4n ≤ 2^47` in `nautyContract`, `SnPre`, `SLoc.Ok.labB`, `RefineSgC`, `Fixed.labB`
(main gets them from zalloc's `p % 16 = 0 ∧ 0 < p`, carried by `MainD.zcall`/`C0`); `NtMid.start`.
Also `SgInitAt` body := `Owned 8 c ⋆ Zeros 8 ⋆ Owned 8 ⋆ Zeros 56` (main leaves junk at +0/+16;
InitSg re-proved, ff95916d). Docs: TRUST.md Part II and the STATUS sparse ledger committed (60e58d58);
their TODO(lead) items wait on `sparse_correct`.

**Done** (axioms propext/Classical.choice/Quot.sound): everything in the dispatch table except
refine_sg (`Sp/Fn/SparseDispatch.lean` `sparseDispatchFull`), search (`nodes_all`), nauty()
(`sparse_nauty_spec`), sparsenauty (`sparse_sparsenauty_spec`), sortindirect (`sortindirect_spec`),
`Final/Sparse.lean` `sparse_correct_of_components` (+ commented templates for `sparse_correct`,
`sparse_elf_correct`), check_trust sparse mode (`check_trust.lean sparse|sparse-final`,
`check_trust.sh` step 5, `scripts/elf_from_lean.py --sparse`: hash 867f7cd0… matches receipt),
draft unreached-site ledger in STATUS.md.

**Left** (handoff file in parentheses):
- refine_sg (HANDOFF-sp-refine.txt, PLAN.md): SegDist = `segDist_of : EntrySeg → CellSeg → SegDist`
  (DistLoop.lean): CellSeg (spDistC, DistC*), EntrySeg (196-223, distvals call; not started).
  SegTrivial (spRefTriv, Triv*). SegNontrivial: reset done (NtRstP `nt_reset`), count phase partial
  (NtCntA/P/S committed; NtCntB/NtCntC uncommitted and failing; rest per spNtA FINAL handoff section),
  cell loop `SegNtCells` from `NtMid` (spNtB, NtL*). Then RefineSg Main / `sparse_refine_sg_spec`.
- sortints (HANDOFF-sp-sort.txt): RunRB (`runr_b`) and PartAll; Sortints.lean (uncommitted) then has no sorry (spSortL).
- main (HANDOFF-sp-harness.txt): MainA..N committed (0..145); spMainD on MainO.. (sparsenauty call,
  output, colour-loop hookup, `Track4.Sp.Fn.Harness.Main.sparse_main_spec`).
- Final: fill the templates in Final/Sparse.lean (plug in sparsenauty/sortindirect directly), add
  imports to proof/Track4.lean, finalize STATUS.md ledger and TRUST.md, run check_trust.sh from a
  clean checkout with TRACK4_SPARSE_FINAL=1 and report the sparse ELF sha256 to main.

## 1. Architecture and where things live

Everything is under `experiments/verified-opt/track4/` on branch `opt/track4`.

- `build.sh`, `receipt.json`: build the ELFs (`.lake/verified-opt/track4/{dense,sparse}`) and
  record the commands and hashes. Sparse ELF sha256 is in `receipt.json` (`elf_sha256.sparse`).
- `kraken/`: Kraken pin and the five patches (trusted). `decoder-check/`: differential test of the
  decoder against objdump (already covers both ELFs). `gen/gen_dense.py`: generates the "L0" layer
  (bytes, decoding, `load` theorem, chunk layouts and transfer lemmas) for one ELF.
- `proof/Track4/`:
  - Trusted: `Proc.lean`, `Elf.lean`, `Decode.lean`, `Statement.lean` (`SparseCorrect` is
    already stated there).
  - Infrastructure: `Contract.lean` (`ProcSpec`, `ProcSpec.call`), `Lift.lean`, `Chunk.lean`,
    `Placed.lean`, `Mem.lean`, `Syscall.lean`, and `Lib/*`. `Lib/*` holds `Cells`, `Heap`, `IO`,
    `RomInv`, `NautyState` (`SLoc`, `SLoc.Ok`, `bssOf`, `NautyStatics`), `NautyTop`
    (`nautyContract`), `Refine`, `Canon`, and so on.
  - `Dense/`: generated L0 for the dense ELF. Don't edit; regenerate with `gen/gen_dense.py`.
  - `Fn/<callee>.lean`: one contract per leaf callee. For example `dense_memset_spec`,
    `dense_isautom_spec`, `dense_updatecan_spec`, `dense_testcanlab_spec`,
    `Fn.RefineP.dense_refine_spec`.
  - `Fn/DenseDispatch.lean`: `denseDispatchFull`, the dispatch-table bundle.
  - `Fn/EmitGenerator.lean`: `dense_userautom`, the userautomproc hook that prints generators.
  - `Fn/Search/`: `Spec.lean` (`nodeSpec`, `NodesAt`, `nodes_spec`, `nodeStack`), `Firstpath/*`
    (`body_first_full`), `Othernode/*` (`body_other_at`, `oleaf_first_full`, `oleaf_full2`), and
    `Nodes.lean` (`nodes_all_of`).
  - `Fn/Nauty/*`: the `nauty()` body. Front half `Front*`, back half `Back*`; `FrontH.lean` has
    `dense_nauty_spec`.
  - `Fn/Harness/*`: `_start` and `nv_start` (`Top.lean`, `dense_correct_of_main`); `main`
    (`MainA`..`MainW3`, `dense_main_spec`); `densenauty` (`Densenauty.lean`).
  - `Final/Dense.lean`: `dense_correct_of_nodes`, `dense_correct_of_leaves`, `dense_correct`,
    `dense_elf_correct`.
- `STATUS.md`: ledger of every unreached call site and branch, with the lemma that discharges it.
- `TRUST.md`, `check_trust.sh`, `check_trust.lean`, `scripts/elf_from_lean.py`: the trust story and
  its reproducible check.
- `lead/`: the sub-agent brief (`BRIEF.md`), `mkscratch.sh` plus `scratch-lakefile.toml`, and all
  agent handoffs (`handoffs/HANDOFF-{firstpath,othernode,nauty,harness}.txt`). The handoffs record
  the per-segment interfaces and the pitfalls each agent hit, and are the best template for sparse.

The proof shape:
- A contract per function, `ProcSpec image entry ra Pre Post` (separation-logic memory, SysV call
  and return).
- Callers use callees only through `ProcSpec.call`.
- Function bodies are proved by `kstep` over short `Eventually (step1 chunk)` segments, then
  lifted to `Proc` and chained.
- The search is proved by induction on level (`nodes_spec`) over two body lemmas, each taking
  `NodesAt (level+1)` for its recursive calls.

## 2. Running sub-agents (copy lead/BRIEF.md into each prompt's reading list)

The rules that mattered:

- **Scratch outside /tmp.** A reboot wiped /tmp mid-project. Each agent gets a scratch Lake
  project `~/track4-scratch/<name>` (`lead/mkscratch.sh`; the lakefile's `srcDir` points at the
  worktree, so scratch builds compile the worktree's files). Never build inside `proof/`. If two
  `lake build`s run in the worktree at once they race on the oleans, so the lead runs only one.
- **Waiting.** Wait only on markers the command writes (`cmd > log 2>&1; echo "EXIT $?" >> log`),
  or on its own PID. Always bound the loop (`end=$((SECONDS+580)); until …`). A tool call
  times out at 10 minutes, so long builds need repeated bounded waits. Never wait on `pgrep` or
  `^real`.
- **Commit often.** The lead commits each file as soon as the agent reports it builds with no
  sorry. After the reboot, uncommitted scratch-only work was the main risk. Agents never commit.
- **Context economy.** Agents last about 250–350k tokens. Each one must append a precise handoff
  (interfaces, the plan, pitfalls) before it stops; tell them to do so at about 200k. Prefer one
  agent per contiguous code range with explicit file-name prefixes, so parallel agents never
  edit the same file. At most about 6 live agents.
- **Statements first** when two agents meet at an interface. One publishes the exact Lean
  statement and the other codes against it as a local Prop. For example, `OLeafFirst` /
  `OLeafSecond` in `BodyOther.lean` let the body be finished before the leaves.
- **No premises that hide correctness.** Sub-lemmas may take hypotheses, but the lead checks that
  each is discharged in the composition: bssOf facts by `rfl`, invariant facts from `SInv` /
  `denseNodeOk`, bounds from `SLoc.Ok` or the contract pre.

## 3. Sparse plan

### 3a. Key fact: shared functions are byte-identical up to absolute addresses

I diffed objdump of dense and sparse, with addresses and RIP displacements masked. These
functions differ only in absolute addresses (statics in .bss, rodata tables):

| Function | Instruction lines | Differing lines |
|---|---|---|
| orbjoin, longprune, shortprune, nextelement | | 0 |
| breakout | 48 | 2 |
| fmperm | | 6 |
| firstpathnode0 | 606 | 4 |
| othernode0 | 767 | 14 |
| nauty | 936 | 42 |
| nv_read | | 18 |
| nv_write | | 38 |

`main` differs substantively (it is `sparse_main.c`).

So the dense proofs of the shared functions should port by changing the address constants,
not by re-proving. The dense proofs mention addresses through:
- `chunkNNN_addrOf` and the per-file `c19aNNN` / `ripNNN` lemmas;
- `bssOf` and the `nautyR` / `NautyStatics` region bases (Lib/NautyState.lean, Lib/NautyTop.lean);
- the rodata bases `nautyRoA`, `nautyOneA`, `MainBit.mainBitA` and the bit tables;
- `denseImage` and `denseImage_exe`.

**Recommended first step:** parametrize the address-bearing definitions by a small per-binary
address record, or generate `Sparse/Addr.lean` with the same names, so that the Search, Nauty and
leaf-callee files can be instantiated for sparse. Look at how many files hard-code `denseImage` /
`chunkNNN` (most do through `Dense.Chunks`). If parametrizing is too invasive, copy the files
into a `Sparse` namespace with a script that rewrites addresses and chunk numbers. The proofs are
`kstep` scripts that depend only on instruction shapes, so they should replay. Budget a spike of
one agent on one function, e.g. `breakout` then `othernode0`, before committing to an approach.

### 3b. Steps, in dependency order

1. **L0 for sparse.** Run `gen/gen_dense.py` on the sparse ELF into `proof/Track4/Sparse/`
   (namespace `Track4.Sparse`, `sparseElf`, `sparseImage`, `sparse_load`). It needs the decodercheck
   binary (`decoder-check/run.sh` builds it) and a namespace/prefix option, so add one. Check that
   `Track4.Sparse.All` builds. This took the longest kernel time in dense (rip `decide` files);
   split files that take over about 10 minutes. Estimate: 1 agent.
2. **Address port of the shared leaf callees.** memset, memcpy, malloc, calloc, free, nauty_zalloc,
   nextelement, orbjoin, shortprune, longprune, breakout, fmperm, fmptn, permset, maketargetcell,
   doref (if reached), exit, nv_read, nv_write, nautil_freedyn, nauty_freedyn and nautil_check.
   Reuse: the dense `Fn/*.lean` contracts. Estimate: 1–2 agents if the port is mechanical, 3–4 if
   not.
3. **New sparse-only callees** (`nausparse.c`; Clight-level specs and models are in NautyVerified's
   `Proofs/Sparse` / `Spec`, so copy the CompCert-free statements). These are reached through
   `dispatch_sparse`; check which slots are non-NULL in the sparse `.data`, as was done for
   `dispatch_graph`:
   - `refine_sg` (6 KB, the largest; dense refine took about 4 agents: Fn/Refine*, NontrivEq, …);
   - `testcanlab_sg` (with `testcanlab_tr`, `comparelab_tr`);
   - `updatecan_sg` (with `updatecan_tr`);
   - `isautom_sg`;
   - `targetcell_sg`;
   - `cheapautom_sg`;
   - `init_sg` / `cleanup_sg` (check whether the slots are NULL; if NULL, discharge like
     `dCleanup = 0`);
   - `nausparse_freedyn`, `nausparse_check`;
   - any sort helpers they call (`sortints`, `sortlists_sg`, `sortindirect`, `sortweights`); grep
     the call graph.

   Then a `sparseDispatchFull` like `Fn/DenseDispatch.lean`. Estimate: refine_sg 4–6 agents;
   the others 1–2 each; about 10–14 agents in all.
4. **Search and nauty body.** Port `Fn/Search/*` and `Fn/Nauty/*`: the address differences above,
   with the dispatch contracts replaced by the sparse ones. `NodesAt` / `nodeSpec` are generic in
   the dispatch bundle `dR`, so the body lemmas should carry over once the addresses are
   parametric. Estimate: 2–4 agents if the port works; dense took about 25 agent sessions from
   scratch.
5. **Harness.** `sparse_main` (graph reading into `sparsegraph` via malloc, `sparsenauty`,
   output), `_start` / `nv_start` (port `Top.lean`), and `SparseEncodes` / `expectedSparse` from
   NautyVerified.Statement. Port `MainA..MainW3` and `Densenauty.lean` as templates.
   Estimate: 3–5 agents.
6. **Final.** `Final/Sparse.lean` with `sparse_elf_correct`; extend `check_trust.lean` /
   `check_trust.sh` / `TRUST.md` with the sparse theorem and ELF hash.

## 4. Lessons learned (each cost at least one agent session)

- **Stack budgets are part of the contracts.**
  - `nodeStack n level dR = 160 * (n + 1 - level) + nodeK dR`: 160 bytes per search level, plus
    the deepest callee.
  - `nautyStack n = 144 + nodeStack n 1 280`; `mainStack n = 512 + (144 + nautyStack n)`;
    `denseStackNeed = mainStack + 24`.
  - Get the frame sizes from the prologues before stating contracts.
  - The dispatch depth `dispatchDepth = 280` bounds every dispatched callee's stack.
- **emitStack = 80 / red zone.** The userautomproc hook (`emitGenerator`) and leaf functions use
  the SysV red zone below `rsp`. Contracts that call them must own the 128 bytes below the
  caller's `rsp` too; `emitStack` (Fn/Search/Spec.lean) is the hook's stack. Leaf callees that
  touch the red zone need it in their `Pre`.
- **cmov always reads its source in Kraken.** `cmove mem, reg` loads `mem` whether or not the
  move happens. So the source must be readable memory even on the not-taken path. Examples are
  the stdout `cmove` in nauty at 0x4043fd, which needs `Owned 8 stdoutA` in `nautyContract`, and
  `cmovl` in main's colour loop.
- **RomInv.** Rodata constants (bit tables, the 1.0 double at `nautyOneA`, the SIMD constants at
  `nautyRoA`, main's bit table) are read from `MachineData.rom`. A load reads `rom` only if the
  address is **absent** from `dmem`. So contracts carry `RomInv romMem base len t`: rom equals the
  image's rom, and those addresses are absent in dmem. This is threaded from `EntryState` through
  `MainContract` and `nautyContract` to the leaves (`ProcSpec.romInv`, `MainBit.lift_tt_ri`,
  `carry_ri`).
- **No-wrap bounds belong in the state invariant.** `SLoc.Ok` gained `pAlt`, `wsLt` and `canongLt`
  (`… + 8*size ≤ 2^47`). `MainContract` gained `mainStack n ≤ rsp ≤ 2^47`, discharged from the entry
  state. `CellsAt` alone allows wrapping, and several callee contracts need these bounds. Add them
  up front for sparse (sparsegraph `v`/`d`/`e` arrays).
- **kstep and kernel pitfalls.** See lead/BRIEF.md. The worst was "(kernel) deep recursion" after
  a 32-bit `lea`: end the lemma at the lea with an `∃ v, … rax := v` post, or `generalize` the
  value.
- **Rip and address `decide` files** of more than about 15 lemmas can take over 30 minutes in the
  kernel. Split them into files of a few lemmas each (Othernode/LeafAutoB*.lean).
- **Unreached sites.** Every static used as a guard (`doschreier`, `writeautoms`,
  `usernodeproc`, `usercanonproc`, `userlevelproc`, `getcanon`, `dInit`, `dCleanup`,
  `needshortprune`, `killRequest`) comes from `bssOf` and is discharged by `rfl` in the
  composition. Record each site in STATUS.md as it is proved. At the end, check that no row is
  pending (see the a296951/1d1fd25 cleanup).
- **Interfaces between halves** (nauty front/back at the firstpathnode0 return; main at 184/221)
  went fastest when the two agents agreed a `structure` for the frame facts (`BackFr`) and an
  `abbrev` for the residue (`BackR`) before proving.
