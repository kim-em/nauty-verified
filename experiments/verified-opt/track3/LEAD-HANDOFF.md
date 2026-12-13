# Track 3 lead handoff (dense)

Written by the first track-3 lead on 2026-12-13, at about 280k tokens. Worktree
`/local/home/kmorrsn/nauty-verified.worktrees/opt-track3`, branch `opt/track3`. Never push.
Read `ARCHITECTURE.md` (approved by the coordinator) and `TRUST.md` first. This file covers the
state, how to run the loop, and the next work.

## 1. State

- **Iteration 0 is proved and reported.**
  - ELF `.lake/verified-opt/track3/frames/f4234e15/dense`, sha256
    `f4234e154aca18d2a721b85aa0accaafeb36f5bee3a81bb3e5ad1582cd94d105`.
  - It is track 4's code with the unreachable `schreier.o`/`naurng.o` code removed; that space
    is the free region F, 0x4098c0..0x40ce15.
  - Theorem `Track3.dense_elf_correct`, an alias of `Track4.Final.dense_elf_correct`, at the
    end of `track4/proof/Track4/Final/Dense.lean`.
  - `check_trust.sh` passes: 30867 constants, axioms propext, Classical.choice and Quot.sound.
    Log: `~/track3-scratch/logs/check_trust0b.log`.
  - All 149 outputs are identical to track 4's.
  - The coordinator makes iteration 0 track 3's baseline curve at the next frame.
- **Commits:** `a668dbf`, `ba351f1`, `0953dc8`, `1ab244f`.
- **No sub-agents are running.** The worktree is clean.
- **`.lake` setup.** Both `.lake` and `track4/proof/.lake` were copied from `opt-track4` with
  `cp -a --reflink=always`: copy-on-write, instant, and it never touches track 4's files. The
  `decoder-check/.lake` was copied the same way. The proof `.lake` is now built for the track-3
  ELF.

## 2. The loop (ARCHITECTURE.md §5)

```
bash experiments/verified-opt/track3/build.sh            # -> .lake/verified-opt/track3/dense, layout.txt
bash experiments/verified-opt/track3/check_decoder.sh    # 0 disagreements expected
cd experiments/verified-opt/track4 && python3 -I gen/gen_dense.py ../../../.lake/verified-opt/track3/dense proof/Track4/Dense
cd proof && lake build Track4.Final.Dense                # ~64 min wall; run in background with an EXIT marker
cd ../../../.. && bash experiments/verified-opt/track3/check_trust.sh
```

Then, per iteration:
1. Update `track3/receipt.json` from `.lake/verified-opt/track3/build.json`.
2. Copy `layout.txt` to `track3/layout-iterN.txt`; the coordinator asked for it in every
   iteration's commit.
3. Copy the ELF to `.lake/verified-opt/track3/frames/<sha8>/dense`.
4. Report the ELF path, the sha256, the `check_trust` output and counts against iteration 0.

Notes:
- `gen_dense.py` must run with the default `--groups 16`, which reproduces the committed files.
- After it runs, check that chunks 0..53 are textually unchanged (diff the
  `chunkNNN_expected` definitions).
- Pieces03 can appear or vanish, depending on the bytes; `git add -A` the Dense directory.

## 3. Next work: `refine` and `refine1` (iteration 1)

The coordinator approved this order: `refine`/`refine1`, then `targetcell`, then `isautom`. The
algorithm is track 1's `clist` plus two-position splitters (`clpair`). The nontrivial pass
follows track 2's `asm/refine_cells.S`, without VEX: use SSE2 `movq` (66 REX.W 0F 6E/7E), or
spill to the stack within the 280-byte budget.

**Sources to read (read-only, in other worktrees):**
- `opt-track1/c/opt/naugraph.c`: track 1's `refine`, `refine_trivial` and `refine1`, the C of
  the algorithm. Track 1's Clight proofs are in
  `opt-track1/NautyVerified/Proofs/{Refine,Refine1}`.
- `opt-track2/experiments/hybrid/asm/refine_cells.S`, with its Kraken proof `Cells*.lean`.
  The proof is layout-generic, `[WellFormedLayout cells]`; use it as the template.
- `opt-track2/NautyVerified/Proofs/RefineCells/{Model,Count,Corr,Hex,HexList,Pop}.lean` and
  `Proofs/Refine/CellList.lean`: the pure layer, model to HexGraphIso.
  - These import only `NautyVerified.Spec.*` and HexGraphIso, so they are CompCert-free.
  - Copy them into this branch, for example under `track4/proof/Track3Pure/` or the parent
    `NautyVerified/` sources plus the `globs` in `track4/proof/lakefile.toml`.
  - Compile them under Kraken's toolchain, as `NautyVerified.Spec.*` already is.
- `opt-track2/experiments/hybrid/LEAD-HANDOFF.md`, "Lessons" (line ~137). The main one is to
  check the model against recorded traces of real calls before freezing it:
  `bench/sg_trace.py` and `sg_model_test.sh` for sparse, `bench/cells_list.sh` and
  `clist_variant.py` for dense.

**The contract is unchanged:** `RefineC.RefineContract` (`track4/proof/Track4/Lib/Refine.lean`).
- Its post is HexGraphIso's `refine ctx level lab ptn active numcells`: `lab`, `ptn`,
  `numcells`, `active`, and `longcode` in `*code`.
- `count` is scratch (`Owned (4*n)`).
- The `DYNALLSTAT` blocks may be reallocated (`NaugraphAt`, `Heap`, `Junk`).
- The stack budget is `dispatchDepth = 280` bytes, callees included.
- Rule 4: no new `.bss`.
- The result must equal HexGraphIso's refine. Track 1's clist is proved to, so the model's
  equivalence proof is the reuse target.

**Rule-2 edits once the routine is proved:**
- `asm/naugraph.s`: `dispatch_graph`'s refine slot becomes `.quad t3_refine`. The refine1
  slot is likewise.
- `Lib/NautyState.lean`: `refineA` and `refine1A` take the new addresses.
- `Fn/DenseDispatch.lean`: `entry_refine` and the bundle's `refine`/`refine1` fields, from the
  new contracts. `dispVals`, `dispBytes` and `bssOf` follow by `decide`.
- Old `refine` becomes dead code. Its proof can leave the import graph, which shortens the
  rebuild.

**Suggested agents (at most 6). Successive agents hand off in files under
`track3/lead/handoffs/`, as track 4 did (`track4/lead/BRIEF.md`).**
1. **Assembly author.**
   - Write `t3_refine`/`t3_refine1` in `asm/t3.s`. Use only the decoder table in
     `track4/proof/Track4/Decode.lean`.
   - Build, check the decoder, then check all 149 outputs against track 4's ELF and random
     instances. Measure cycles (`perf stat -e cycles:u`; the profile scripts are in
     `~/track3-scratch/prof/`).
   - Expected: `refine` is 73% of cycles now. Track 2's ELF with this algorithm takes 8.75 s
     against track 4's 14 s.
2. **Model and pure proof.**
   - Write a Lean model of the routine, loop by loop. Check it against traces recorded from the
     assembly, using a gdb or ptrace harness (or an instrumented build) to dump the arguments
     and results of each call.
   - Prove model = Hex refine, reusing track 2's pure layer.
   - Publish the statement first, so that agents 3 and 4 can code against it.
3. and 4. **Kraken block and loop proofs** of the trivial and the nontrivial passes against the
   model, in the style of `CellsBlocks*`/`CellsLoop*`. Run them in parallel, with separate file
   prefixes.
5. **Contract assembly**, the rule-2 edits, the rebuild and the trust check.

Each agent's final message is its report to the lead. Agents never commit; the lead commits
each file once it builds with no `sorry`. Scratch Lake projects go in `~/track3-scratch/<name>`,
made with `track4/lead/mkscratch.sh` (adapt its paths to this worktree).

## 4. Pitfalls met

- **No `/tmp`.** `track4/decoder-check/run.sh` uses `mktemp` in `/tmp`; use
  `track3/check_decoder.sh` instead.
- **Kraken setup.** `track4/kraken/setup.sh` fails on an already set-up `.lake/kraken`
  (`HEAD` is the pin plus five patches). `track3/check_trust.sh` handles this by checking the
  patch-ids instead.
- **Long waits.** Tool calls are moved to the background after about 180 s. Wait in bounded
  loops of about 170 s on the log's `EXIT` marker, and never start a second waiter on the same
  log.
- **Rodata and `.eh_frame`.** `.eh_frame` shrank without schreier's FDEs. `build.sh` pads the
  read-only segment back to 0x40f168 (two link passes, `asm/pad.ld.in`), because 13 proof files
  name file pieces by offset (`densePiece_d000/e000/f000/10000`).
- **Calls into removed code.** Calls to removed functions must name track 4's addresses
  (`call 0x40a7d0` in `nauty.s`). Do not use `--defsym`: the absolute symbols land in the
  symbol table, and objdump then restarts decoding there and disagrees with the decoder.
- **Filler.** `.nops N, 11` filler decodes fine (gas starts it with a `jmp` to the region's
  end, which is unreachable). F's filler chunk is about 1244 directives. Keep new code at the
  start of F, so the filler stays one chunk.
- **Host load.** The host is shared and often runs at load 80–150. Timings drift; compare
  paired runs on a pinned CPU.
