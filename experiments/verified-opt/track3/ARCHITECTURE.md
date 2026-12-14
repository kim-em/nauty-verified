# Track 3 (dense): the iteration loop

Status: **proposed 2026-12-13**, for review by the track-3 lead's manager before any large
implementation. Branch `opt/track3`, forked from `opt/track4` @ `3e2d47c` (route a).

Track 3's artifact is a static x86-64 ELF built from assembly alone. Its theorem is track 4's
`Track4.Final.dense_elf_correct`, restated about the new bytes:
`∃ img, load denseElf denseSplits = .ok img ∧ DenseCorrect img denseStackNeed`, with
`denseElf` the exact bytes of the new file. The trust base stays track 4's: the Lean kernel,
Kraken at `7e805ea` with the five patches, the decoder, the ELF loader model and the process
model. Every iteration must end with that theorem, with the same axioms, about the bytes that
get benchmarked.

## 1. Measurements that shape the design

**Profile of the track-4 ELF.** This is `perf record -e cycles:u` over the 149 dense benchmark
inputs, run in one process after another on one CPU. User time is 15.5 s and system time
0.18 s.

| Function | User cycles | How it is reached |
|---|---:|---|
| `refine` | 73.0% | dispatch slot |
| `targetcell` (the `bestcell` core) | 17.8% | dispatch slot |
| `isautom` | 5.1% | dispatch slot |
| `nextelement` | 1.2% | direct call |
| `permset` | 0.6% | direct call |
| `cheapautom` | 0.6% | dispatch slot |
| `nv_read` | 0.5% | direct call |
| `nv_write` | 0.4% | direct call |
| everything else | < 1% | |

- Four functions reached only through `dispatch_graph` (`.data`, 0x410080) take 96.5% of the
  cycles.
- Inside `refine`, the hot spots are two loops. The first is the popcount count loop
  (`setinter`) for nontrivial cells, at 0x4080e4..0x4080f8, about 35%. The second is the
  bit-table membership test in the trivial-cell pass, at 0x408510..0x408574, about 20%.
- These are the loops that track 1's `clist`/`clpair` and track 2's `refine_cells` attack.

**How the track-4 proof depends on addresses.** It has 438 files and 143k lines under
`proof/Track4/{Fn,Lib,Final}`.
- 179 files hold 1702 literal code addresses (`0x40....`).
- Many proofs name chunks by index (`chunk000`..`chunk053`) and their concrete starts:
  - the `c19aNNN` and `ripNNN` `decide` lemmas;
  - the per-file address facts of the search and nauty bodies.
- 110 literal directive offsets in 40 files: `denseProg.toExecutable.addrOf 5293`, and so on.
- 13 files name file pieces by file offset:
  - `densePiece_d000 ++ densePiece_e000 ++ densePiece_f000` is the read-only segment;
  - `densePiece_10000` is `.data`;
  - `List.replicate 0x20380 0` is `.bss`.
- The `.bss` statics are split at fixed addresses (`Fn/IOInit.lean`, `Lib/NautyState.lean`).

The leaf proofs are mostly layout-generic. For example, `chunk031_spec [WellFormedLayout
chunk031]` is generic, and only a 5-line wrapper is concrete. The search, `nauty()`, harness
and RIP-relative facts are concrete. Moving any retained byte would break a large part of the
proof, so the design never moves one.

**The search is already parametric in the hot functions.** `NodesAt dR` and `nodeSpec` take
the dispatch bundle `DispatchBundle` (`Lib/Dispatch.lean`): one contract per slot, each at the
address its slot holds (`dispVals`, `Lib/NautyTop.lean`). Replacing a dispatched routine
therefore means proving the new routine against the *same* contract. That is
`RefineC.RefineContract`, `targetcellContract`, `IsautomC` or `CheapautomC`. `Fn/Search/*` and
`Fn/Nauty/*` do not change.

## 2. From track 4's ELF to an editable source that rebuilds byte-identically

**The sources are gcc's assembly.** `asm/*.s` is `gcc -O4 -mpopcnt -S` of exactly track 4's
compile commands (`track4/build.sh`), plus `start.S`.
- Assembling and linking these files with track 4's link line reproduces track 4's ELF
  **byte-identically** (sha256 `99bb6608…1408`; checked 2026-12-13).
- From now on the `.s` files are the maintained source. There is no C step in track 3's build
  (`build.sh`): `as` assembles each file, and `gcc -nostdlib` links them, acting only as the
  `ld` driver.

**Frozen file layout.** The track-3 ELF keeps track 4's program headers, segment addresses and
sizes, and every file offset:
- code `0x401000..0x40ce15`;
- read-only data `0x40d000..0x40f168`;
- `.data`/`.bss` `0x410000..0x430480`.

`build.sh` pins `.rodata` and `.data` (`--section-start`, `-Tdata`). It pads the read-only
segment after `.eh_frame` back to track 4's size: two link passes and `asm/pad.ld.in`. The
filler in `t3.s` (`.nops`) brings the code segment to track 4's end. `tools/layout_check.py`
lists every byte range, by virtual address, that differs from track 4's ELF. That list is the
review artifact of each iteration.

**The free region F = 0x4098c0..0x40ce15 (13.6 KB).** track 4 links `schreier.o` and
`naurng.o` last. Their code is never reached (`doschreier = 0`; see track4/STATUS.md).
- `asm/schreier_data.s` and `asm/naurng_data.s` keep only their data sections. Jump-table
  entries into the removed code become 0 (`tools/strip_text.py`).
- The seven unreachable calls into them in `nauty.s` name track 4's addresses
  (`call 0x40a7d0`), so their bytes do not change.
- Track 3's routines live in F (`asm/t3.s`), followed by decodable filler up to 0x40ce15.

**Iteration 0, done.** ELF `f4234e15…d105`, from this commit's `build.sh`.
- Code below 0x4098c0, the `.rodata` proper (apart from schreier's zeroed jump table at
  0x40dda0), and all of `.data`/`.bss` are byte-identical to track 4's.
- The differences are confined to three places: F, the `.eh_frame` tail (schreier's FDEs are
  gone, zero padding instead), and the ELF header's section-table fields.
- It executes exactly track 4's instructions, so its speed is track 4's.
- The decoder's differential check passes: `check_decoder.sh`, 9944 instructions and 0
  disagreements, whole and per chunk.
- `gen_dense.py` regenerates L0. Chunks 0..53 come out textually identical, and chunk 54 is F.
- File pieces keep their names because the offsets are unchanged.
- **Proved.** `Track4.Final.dense_elf_correct` holds about these bytes, with no proof edits.
  `check_trust.sh` passes: 30866 constants, axioms `propext`, `Classical.choice` and
  `Quot.sound`, and `denseElf` hashes to `receipt.json`'s `f4234e15…`.
- All 149 outputs are byte-identical to track 4's.
- The ELF is at `.lake/verified-opt/track3/frames/f4234e15/dense`.

## 3. How proofs survive edits

**Rule 1 (never move retained code).** Every byte outside F and outside declared `.data`
slots stays at track 4's address. So do the chunk indices 0..53 and their directive offsets.
Under this rule the regenerated L0 is textually identical for every retained chunk, and all
existing proofs replay unchanged.

**Rule 2 (redirect through dispatch slots).** A new version of a dispatched routine (`refine`,
`refine1`, `targetcell`, `isautom`, `cheapautom`, `testcanlab`, `updatecan`) is written into F,
and its `dispatch_graph` slot points at it. The old body stays where it is as dead code, and it
still decodes. The proof changes are:
1. `Lib/NautyState.lean`: the address abbreviation, for example `refineA`, becomes the new
   entry. `dispVals`, `DispAt`, `dispBytes` and the `bssOf` facts follow by `decide`/`rfl`.
2. `Fn/DenseDispatch.lean`: the bundle field is proved from the new routine's contract
   (`entry_refine` and `refine := …`). The old routine's proof drops out of the import graph, unless the new routine falls back to it (iteration 1's `t3_refine` does, so `Fn/Refine*` stays).
3. The new routine's own proof, against the unchanged contract. The stack budget `dR` is
   `dispatchDepth = 280` bytes, so the new routine must use at most that, callees included.
4. Nothing else. The search, `nauty()`, harness and final composition are parametric in the
   bundle.

**Amendment 2a (coordinator, 2026-12-14).** Retained code may change only in the rel32
displacement fields of existing `call`/`jmp` instructions, to redirect a direct call into F (first
use: refine_sg's two `call sortints`, sparse). No instruction length, offset or directive size may
change, so the layout diff outside F is exactly those displacement bytes; each such edit is listed
in the iteration's layout file with its old and new bytes. The callee is proved against the old
callee's unchanged contract, and the callers' proofs are re-elaborated with the new target
constant. Rule 2 is an engineering rule for proof stability, not part of the trust story: the
theorem is about whatever bytes the ELF holds.

**Rule 3 (new code is layout-generic).** New routines are proved the way track 2 proves
`refine_cells` (`opt-track2:experiments/hybrid/Cells*.lean`): block and loop lemmas over
`[WellFormedLayout chunk]` with labels, then a short wrapper to `denseImage` at the chunk's
place. Moving a routine within F, or reordering F, then costs only the wrapper.

**Rule 4 (no new `.bss`, no new statics in contracts).** Scratch memory comes from what the
existing contracts already own:
- `count` (scratch in `RefineContract`);
- naugraph.c's `DYNALLSTAT` blocks (`NaugraphAt`, reallocated through `nauty_zalloc`, `Heap`,
  `Junk`);
- the stack, within `dR`.

Growing `.bss` would move the file pieces and the statics split, and it would thread a new
region through `EntryState` → `main` → `nauty` → the bundle.

**Deferred: position-independent contracts.** The alternative is to parametrise every contract
by the image, as `ProcSpec img` together with `Has img chunk addr` hypotheses. Generated stable
names would replace the literal offsets: `chunkNNN_off`, `denseRo`, `denseData`, `denseBssLen`.
- It is a one-time refactor of about 160 files: 798 mentions of `denseImage`, 110 offset
  literals and 13 piece-name files.
- It would let retained code move, `.bss` grow and rebuilds stay incremental.
- Rules 1–4 cover everything in the profile above, so I do it only when an optimisation needs
  retained code to move. Examples: replacing a directly called function (`nextelement`,
  `permset`, `nv_read`), changing `nauty()`'s interface or keeping state across `refine` calls.

## 4. Cost of re-checking `dense_correct` after an edit

Per iteration:
- `build.sh`: under 1 s.
- `check_decoder.sh`: under 1 s.
- `gen_dense.py`: under 1 s.
- `lake build Track4.Final.Dense`: everything imports `Track4.Dense.All`, so every Track4
  module rebuilds.
  - Measured on iteration 0's ELF (log `~/track3-scratch/logs/rebuild0.log`): **64 min wall,
    7.8 CPU-hours over the 449 rebuilt modules**, on this 192-core host at load 80–145. Every
    proof replayed with no edit.
  - Track 4's clean-checkout build took 64 min wall and 8.4 CPU-hours over the modules.
  - The critical path is the othernode0 RIP/address `decide` files (`Othernode/Rip*`,
    `LeafAutoB*`), at 20–27 min each.
- `check_trust.lean`: about 1 min.

The routine's own proof is developed in a scratch Lake project (`track4/lead/mkscratch.sh`)
against the regenerated L0. Only the final composition needs the full rebuild, so the rebuild
is about one hour of machine time per iteration. Proof work takes days. If the rebuild becomes
the bottleneck, the deferred refactor (§3) makes it incremental: it would rebuild only modules
that import the changed chunk.

## 5. The loop, step by step

1. **Edit** `asm/t3.s` (new routines in F) and, for a redirect, the slot in `asm/naugraph.s`'s
   `dispatch_graph`.
2. **Build** (`build.sh`). Check that `layout.txt` shows differences only in F, the declared
   slots, the `.eh_frame` tail and the ELF header. Run `check_decoder.sh` and the
   full-output check of the new ELF on all 149 inputs against `expected` (the manifest
   hashes).
3. **L0**: `python3 -I track4/gen/gen_dense.py <elf> track4/proof/Track4/Dense`. Check that
   only F's chunks changed (diff the chunk definitions).
4. **Prove** the new routine against the unchanged contract: a model, the model's equivalence to
   HexGraphIso, then the Kraken proof (§6). Then make the two-line edits of rule 2.
5. **Re-check**: `lake build Track4.Final.Dense`, then `check_trust.lean`. This is the axiom
   audit and the `denseElf` hash against `track3/receipt.json`.
6. **Report** the ELF path and sha256 to the lead; the benchmark agent measures the frame.
   Commit.

`build.sh` with no argument writes `.lake/verified-opt/track3/dense`. Each reported ELF is
also copied to `.lake/verified-opt/track3/frames/<sha8>/dense` so that it stays fixed.

## 6. Order of work and the proof plan per routine

1. **`refine`** (73%) and **`refine1`** (`m = 1`, used for small `n`).
   - The algorithm is track 1's `clist`: refine keeps the cell list in `count`, so the trivial
     and nontrivial passes walk cells instead of scanning `ptn`. It adds `clpair`'s
     two-position splitters.
   - The nontrivial pass is in the shape of track 2's `asm/refine_cells.S`, rewritten in the
     decoder's instruction set: SSE2 `movq` instead of VEX `vmovq` (see §8).
   - Proof:
     - (a) A Lean model of the routine, loop by loop, as track 2's
       `NautyVerified/Proofs/RefineCells/Model.lean`.
     - (b) The model equals `Hex.GraphIso.Nauty.refine`. This reuses the CompCert-free pure
       layers on `opt/track1`/`opt/track2`: `RefineCells/{Model,Count,Corr,Hex,HexList,Pop}`
       and `Refine/CellList`, which import only `NautyVerified.Spec.*` and HexGraphIso. They
       are copied into this branch and compiled under Kraken's toolchain, as track 4 already
       does for `NautyVerified.Spec.*`.
     - (c) The Kraken proof of the assembly against the model, as layout-generic block lemmas.
     - (d) `RefineContract` at the new entry.
   - For scale: track 4's proof of gcc's `refine` is 17.9k lines and took about 4 agents.
     Track 2's `refine_cells` proof is 6.6k lines.
   - Expected gain: track 2's dense ELF, with this algorithm and that routine, takes 8.75 s
     against track 4's 14 s. Most of the difference is `refine`.
2. **`targetcell`** (18%): the `bestcell` core. Candidates:
   - track 1's word window (`window2`);
   - a hand-written loop that scores only the cells `refine` leaves non-trivial (the cell list).
3. **`isautom`** (5%): track 1's `isautomw2`, a word-wise walk of each row with `bsr` instead of
   `nextelement` and the bit table.
4. The rest (`nextelement`, `permset`, `cheapautom`, I/O) is under 3% together, and most of it
   needs the deferred refactor.

**I/O.** Track 4's freestanding layer is already buffered both ways (64 KiB `read` and `write`
buffers, `nv_read`/`nv_write`). In track 3 it is assembly (`asm/freestanding.s`), and it is
already Kraken-proved (`Fn/NvRead.lean`, `Fn/NvWrite.lean`). It costs 0.9% of user cycles, and
system time is 1.1% of the total, mostly process start. A faster decimal parser or printer gains
under 1%. It waits until the deferred refactor, because `nv_read` and `nv_write` are called
directly from `main`.

## 7. Sub-agents (at most 6, each reporting to the track-3 lead)

Each agent gets a scratch Lake project under `~/track3-scratch/<name>`
(`track4/lead/mkscratch.sh`) and its own file prefix, for example `Fn/T3Refine/*`. Agents do not
commit; the lead commits each file once it builds with no `sorry`. The track-4 rules in
`track4/lead/BRIEF.md` apply: bounded waits, handoffs at about 200k tokens, statements first at
interfaces.

For `refine`, the split is:
1. Port the pure layer, and state and prove model = Hex.
2. Write and test the assembly against the C (`clist`/`clpair`) and the model on the 149 inputs
   plus random instances.
3. and 4. Do the Kraken block proofs for the trivial and nontrivial passes.
5. Assemble the contract, and do the rule-2 edits.

## 8. Trust base

Unchanged from track 4 (`track4/TRUST.md`); `track3/TRUST.md` will restate it for the new ELF.
- New assembly may use only the encodings in `Track4/Decode.lean`'s table. That table is
  general-purpose ALU, `popcnt`, `bsr`, `bts`/`btc`, `cmovcc`, `setcc` and SSE2/SSSE3/SSE4.1
  128-bit integer ops; there is no VEX, `bsf`/`tzcnt`, `lzcnt`, BMI or AVX.
- An extension would change the trusted decoder and need a new Kraken patch, for example VEX
  `vmovq` (which track 2 uses) or `tzcnt`. It would be listed in `track3/TRUST.md` with its
  justification, together with a `decoder-check` and hardware differential tests, and flagged
  in the report. None is planned.
- The build tools (`as`, `ld`), the scripts under `tools/` and `gen_dense.py` are not trusted:
  the theorem is about the bytes.

## 9. Open points for the lead

- **Theorem name.** The theorem keeps track 4's name, `Track4.Final.dense_elf_correct`, and
  track 4's module tree stays in `experiments/verified-opt/track4/proof` on this branch, which
  avoids moving 3000 modules. `track3/receipt.json` and `track3/check_trust.sh` identify the
  track-3 ELF. A `Track3.dense_elf_correct` alias is cheap, if wanted.
- **Frame 0 of track 3.** Iteration 0 (`f4234e15…`) is proved and runs the same instructions
  as track 4. It is the baseline of track 3's line; measure it, or count it as track 4's frame.
