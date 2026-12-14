# Track 4 trust boundary (dense and sparse)

Track 4 proves two end-to-end theorems, one per ELF: dense nauty (`dense_elf_correct`, Part I)
and sparse nauty (`sparse_elf_correct`, Part II). They share the trusted base; Part II lists only
what differs.

# Part I: dense

## The theorem

`Track4.Final.dense_elf_correct` (proof/Track4/Final/Dense.lean):

```lean
theorem dense_elf_correct : ∃ img, load denseElf denseSplits = .ok img ∧
    DenseCorrect img Track4.Fn.Harness.Top.denseStackNeed
```

`denseElf` is the exact byte list of the ELF `dense`, 73528 bytes, sha256
`99bb6608b065dc49b72ea6d215199816618294cf50202bc008aed8b3edca1408`. The same hash is recorded in
`receipt.json` (`elf_sha256.dense`). The ELF is gcc 11.5.0 at `-O4 -mpopcnt`, the flags nauty's
own `./configure --enable-generic` selects. It compiles nauty 2.9.3's unmodified sources and the
harness, linked statically against `start.S` and `freestanding.c` (see `build.sh`, `receipt.json`).
The compiler, assembler and linker are **not** trusted: the theorem is about the bytes they
produced.

`DenseCorrect img stackNeed` (proof/Track4/Statement.lean) covers every coloured graph `G` with
`0 < n ≤ maxN` and `k ≤ maxN` (`maxN = 65536`), and every input list `ins` with `Encodes G ins`.
Take the process Linux starts from `img`, with `decimalLines ins` on standard input and a stack of
at least `stackNeed n` bytes. On **every** execution, it exits with status 0 having written exactly
`decimalLines (expected G)`, all of it to standard output. `Encodes`, `expected` and `maxN` are
NautyVerified's statement definitions (NautyVerified/Statement/Expected.lean), the same ones the
other tracks use.

`dense_correct : DenseCorrect denseImage denseStackNeed` is the same theorem about the loaded
image. Its proof composes `dense_correct_of_main`, `dense_main_spec`, `dense_nauty_spec` and
`nodes_all_of`, with no premises. Every call site that is never reached is discharged by proof
inside the contract of the function that contains it, never taken as a premise. STATUS.md lists
each one with its discharging lemma.

## Axioms

`propext`, `Classical.choice` and `Quot.sound` only. There is no `sorry`, no `native_decide` and
no axiom declared under `Track4`; `check_trust.lean` checks this for all 31526 constants in the
import closure.

## Trusted base

| Item | Where | Why it is trusted / how it is checked |
|---|---|---|
| Lean 4 kernel | toolchain in `proof/lean-toolchain` | checks every proof |
| Kraken x86-64 semantics | https://github.com/AeneasVerif/kraken at `7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21`, set up by `kraken/setup.sh` | the machine model; `Proc.step` is one Kraken step |
| Five Kraken patches | `kraken/patches/0001`–`0005` (see `kraken/README.md`) | add the instructions the ELF uses that Kraken lacked (sign extension, `bts`, `syscall`, SSE integer and scalar double ops), `Effects.syscall`, and read-only memory `MachineData.rom`; `0005` adds hardware differential tests for the new instructions. Written by an AI agent, reviewed only by the track-4 tests, not yet by Kraken's maintainers |
| Byte decoder | `proof/Track4/Decode.lean` | turns `.text` bytes into a Kraken `Program`; accepts only the listed encodings and rejects everything else. Checked against objdump on both ELFs, whole and per chunk, plus rejection tests (`decoder-check/run.sh`). A wrong decoding would make the theorem about the wrong program, so this is trusted, not proved |
| ELF loader model | `proof/Track4/Elf.lean` (`load`) | reads the program headers; maps writable segments to data memory and read-only segments to `rom`; decodes the code segment. `dense_load : load denseElf denseSplits = .ok denseImage` is proved by kernel evaluation |
| Process model | `proof/Track4/Proc.lean` (`Proc`, `Syscall`, `Sys`, `Proc.step`, `EntryState`, `WroteExactly`) | Linux as the program sees it: `read(0,…)` (any 1..min count, 0 at EOF), `write(1 or 2,…)` (any 1..len count), anonymous `mmap` (any fresh page-aligned user address, zeroed), `exit`/`exit_group` (status `rdi mod 256`). Every kernel choice is quantified universally. Any other syscall, unmapped buffer or Kraken fault has no successor, so the proof must show it never happens |
| Statement | `proof/Track4/Statement.lean` (`ImageCorrect`, `DenseCorrect`), `decimal`/`decimalLines` in `Proc.lean`, NautyVerified's `Encodes`/`expected` | what is claimed |

## Named environment assumptions

These are stated as definitions in `Proc.lean` and are not theorem hypotheses:

1. **No signals.** The model has no signal delivery, so there is no `EINTR` and no asynchronous
   interruption.
2. **`mmap` succeeds.** The kernel does not run out of memory. `mmap` returns some fresh
   page-aligned address (`Image.Fresh`), chosen universally, never an error.
3. **The stack.** At entry `rsp` is 16-byte aligned, `rsp ≤ 2^47`, and the `stackBytes` bytes
   below it are mapped, apart from code and segments, with arbitrary contents (`EntryState`). The
   theorem requires `stackBytes ≥ denseStackNeed n`. Here `denseStackNeed n = mainStack n + 24`,
   `mainStack n = 512 + (144 + nautyStack n)`, `nautyStack n = 144 + nodeStack n 1 280`, and
   `nodeStack n level dR = 160 * (n + 1 - level) + nodeK dR`. The size is linear in `n` from the
   search recursion depth.
4. **Initial state.** The direction flag is clear. Every other register, flag and vector register
   is arbitrary.

## Reproducing the check

```
experiments/verified-opt/track4/check_trust.sh [DENSE_ELF]
```

From a clean checkout, this script does four things:
1. Sets up Kraken at the pin with the patches.
2. Builds `Track4.Final.Dense`.
3. Runs `check_trust.lean`, which checks the axiom closure and prints the axioms of each
   end-to-end theorem.
4. Reassembles `denseElf` from the proof sources (`scripts/elf_from_lean.py`) and checks its
   sha256 against `receipt.json`. If a built ELF is given or present, it checks that ELF too.
   `build.sh` rebuilds the ELF from the pinned nauty release.

# Part II: sparse

## The theorem

`Track4.Final.sparse_elf_correct` (proof/Track4/Final/Sparse.lean):

```lean
theorem sparse_elf_correct : ∃ img, load sparseElf sparseSplits = .ok img ∧
    SparseCorrect img sparseStackNeed
```

`Track4.Sparse.sparseElf` (proof/Track4/Sparse/File.lean, generated by `gen/gen_dense.py`) is the
exact byte list of the ELF `sparse`, 90880 bytes, sha256
`867f7cd0d0fe08fe3f8322e8a93811d0bee94fec27d85ade2842ff2031e78875`. The same hash is recorded in
`receipt.json` (`elf_sha256.sparse`). The ELF is built by the same `build.sh` with the same gcc
11.5.0 at `-O4 -mpopcnt` from the same unmodified nauty 2.9.3 sources. It links `sparse_main.c`
and `nausparse.c` where the dense ELF links `dense_main.c` and `naugraph.c` (`receipt.json`
`commands`). As for dense, the compiler, assembler and linker are **not** trusted.

`SparseCorrect img stackNeed` (proof/Track4/Statement.lean) is the same `ImageCorrect` as
`DenseCorrect`, with the graph type, input encoding and expected output changed. It covers every
coloured sparse graph `G : Hex.GraphIso.Sparse.Colored n k` with `0 < n ≤ maxN` and `k ≤ maxN`
(`maxN = 65536`), and every input list `ins` with `SparseEncodes G ins`. The graph is HexGraphIso's
`Hex.SparseGraph`: undirected, loopless, with strictly increasing neighbour lists. Take the
process Linux starts from `img`, with `decimalLines ins` on standard input and a stack of at
least `stackNeed n` bytes. On **every** execution, it exits with status 0 having written exactly
`decimalLines (expectedSparse G)`, all of it to standard output.

`SparseEncodes` and `expectedSparse` are NautyVerified's statement definitions
(NautyVerified/Statement/SparseExpected.lean), which depend only on HexGraphIso.
`SparseEncodes G ins` says `ins = sparseInput G`: `n`, then the colour of each vertex, the degree
of each vertex, and the neighbour lists in vertex order. `expectedSparse G` is
`sparseOutput (Nauty.Sparse.runColored G)`, the output of HexGraphIso's sparse search on `G`: each
generator emitted (tag 1), the canonical labelling (2), the orbits (3), the canonical graph's rows
(4) and the statistics (5), ending with `errstatus = 0`.

`sparse_correct : SparseCorrect sparseImage sparseStackNeed` is the same theorem about the
loaded image. `sparse_elf_correct` follows from it and `Track4.Sparse.sparse_load :
load sparseElf sparseSplits = .ok sparseImage`. The proof of `sparse_correct` applies
`sparse_correct_of_components` to the contracts of `main` (`sparse_main_spec`), `sparsenauty`
(`sparse_sparsenauty_spec`), `refine_sg` (`sparse_refine_sg_spec`), `sortints`
(`sortints_spec`) and `sortindirect` (`sortindirect_spec`). That reduction already contains the
rest: the dispatch table (`sparseDispatchFull`), `distvals`, the generator hook
(`Emit.sparse_userautom`), `nauty()` (`sparse_nauty_spec`), both search nodes at every level
(`nodes_all`) and the harness's outer layer (`sparse_correct_of_main`). There are no premises. As
for dense, every call site that is never reached is discharged by proof inside the contract of
the function that contains it, never taken as a premise. STATUS.md ("Sparse: unreached call
sites") lists each one with its discharging lemma.

As landed (Final/Sparse.lean): `sparse_correct` is `sparse_correct_of_components` applied to
`sparse_main_spec`, `sparse_sparsenauty_spec`, `fun _ _ _ => Track4.Sp.Fn.sparse_refine_sg_spec`,
`sortints_spec` and `sortindirect_spec`, and `sparse_elf_correct` is
`⟨sparseImage, sparse_load, sparse_correct⟩`. `sparse_refine_sg_spec` (Sp/Fn/RefineSg.lean) is
`RefineSg.refine_of_segs` applied to its six segment proofs and to the contracts of `distvals`,
`sortints` and `sortindirect`.

## Axioms

`propext`, `Classical.choice` and `Quot.sound` only. There is no `sorry`, no `native_decide` and
no axiom declared under `Track4`. `check_trust.lean sparse-final` checks this for every constant
in the import closure of `Track4.Final.Sparse`, and prints the axioms of each sparse end-to-end
theorem: `sparse_elf_correct`, `sparse_correct`, the five component contracts above, and the
theorems already plugged into the reduction (`sparseTheorems` in `check_trust.lean`).

`check_trust.lean sparse-final` prints "trust check passed: 58751 constants, axioms [propext,
Quot.sound, Classical.choice]" (the dense mode prints 31526 constants).

## Trusted base

The trusted base is the dense one (Part I): the Lean kernel, Kraken at the same pin with the
same five patches, the byte decoder, the ELF loader model `load`, the process model and the
statement. None of these files has changed for sparse. `git diff 3e2d47c` is empty on `Proc.lean`,
`Elf.lean`, `Decode.lean`, `Statement.lean` and `kraken/`. What is specific to sparse:

| Item | Where | Why it is trusted / how it is checked |
|---|---|---|
| The sparse ELF bytes | `receipt.json` `elf_sha256.sparse`; `Track4.Sparse.sparseElf` (proof/Track4/Sparse/File.lean and the generated `Pieces*`/`Code*` files) | the theorem is about `sparseElf`. `scripts/elf_from_lean.py --sparse` reassembles it from the Lean sources and `check_trust.sh` compares its sha256 with the receipt and with the built ELF |
| Byte decoder on the sparse ELF | `proof/Track4/Decode.lean`, `decoder-check/run.sh` | the same decoder. `decoder-check/run.sh` checks it against objdump on both ELFs, whole and per chunk. `sparse_load` (proof/Track4/Sparse/Load.lean) is proved by kernel evaluation |
| Statement | `SparseCorrect` in `proof/Track4/Statement.lean`; NautyVerified's `SparseEncodes`/`expectedSparse` (NautyVerified/Statement/SparseExpected.lean), HexGraphIso's `Sparse.Colored`, `Nauty.Sparse.runColored` | what is claimed |
| The stack bound | `sparseStackNeed` (proof/Track4/Sp/Fn/Harness/Top.lean) and the abbreviations it unfolds to (below) | appears in the statement. It only weakens the claim when it is larger, so a reader need only check it is a reasonable size |

The values `.data` and `.rodata` hold at entry are not assumptions. These are the options block,
`dispatch_sparse`, and the two `vmark` stamps (32000) that nausparse.c's mark arrays rely on. The
proof reads them from the image `load` builds from `sparseElf`, as dense does for its `.data`.

## Named environment assumptions

The same four as dense (Part I), from the same `EntryState` and process model, with no others:

1. **No signals.**
2. **`mmap` succeeds** (`Image.Fresh`, chosen universally).
3. **The stack.** As for dense, with `stackBytes ≥ sparseStackNeed n`. Here
   `sparseStackNeed n = mainStackS n + 24`, `mainStackS n = 376 + 16 + 8 + sparsenautyStack n`,
   `sparsenautyStack n = 104 + 48 + 8 + nautyStack n` (Sp/Fn/Harness/SparsenautyDefs.lean),
   `nautyStack n = 144 + nodeStack n 1 dispatchDepth` (Sp/Lib/NautyTop.lean),
   `nodeStack n level dR = 160 * (n + 1 - level) + nodeK dR` with `nodeK dR = 1024 + dR`
   (Sp/Fn/Search/Spec.lean), and `dispatchDepth = refineSgD = 912`, which is `refine_sg`'s
   frame plus `sortints`/`sortindirect`'s, including their 128-byte red zone
   (Lib/SparseDispatch.lean). That is, `sparseStackNeed n = 160 n + 2664` bytes (dense:
   `160 n + 2128`); the lead checked this closed form in Lean by unfolding the abbreviations and `omega`. It is linear in `n` from the search recursion depth.
4. **Initial state.** The direction flag is clear. Every other register, flag and vector register
   is arbitrary.

## Reproducing the check

```
TRACK4_SPARSE_FINAL=1 experiments/verified-opt/track4/check_trust.sh [DENSE_ELF [SPARSE_ELF]]
```

From a clean checkout this runs the dense check (Part I, steps 1-4), then step 5 for sparse:
1. Builds `Track4.Final.Sparse`.
2. Runs `check_trust.lean sparse-final`. It checks the axiom closure, requires every sparse
   end-to-end theorem to exist, and prints each one's axioms. Without `TRACK4_SPARSE_FINAL=1`,
   the mode is `sparse`, which reports theorems not yet proved as pending until
   `sparse_elf_correct` exists.
3. Reassembles `sparseElf` from the proof sources (`scripts/elf_from_lean.py --sparse`) and
   checks its sha256 against `receipt.json` `elf_sha256.sparse`. If a built sparse ELF is given
   (second argument) or present at `.lake/verified-opt/track4/sparse`, it checks that ELF too.

The script ends with "track 4 sparse trust check passed".

Recorded run (2026-12-14): `TRACK4_SPARSE_FINAL=1 check_trust.sh` in a fresh clone of opt/track4,
exit 0. The run was first started at 5e21c709 and killed by an external SIGTERM partway through the
dense build; it was resumed in the same clone at b9f6e8e3, which differs from 5e21c709 only in
`kraken/setup.sh` (accepting an already-applied patch series on a re-run), so every proof source
is identical. It printed "track 4 dense trust check passed" (denseElf and receipt `99bb6608…1408`),
the sparse-final axiom list (every end-to-end and component theorem: propext, Classical.choice,
Quot.sound; `sparse_load`: propext, Quot.sound), "trust check passed: 58751 constants", and
`sparseElf` = receipt `elf_sha256.sparse` =
`867f7cd0d0fe08fe3f8322e8a93811d0bee94fec27d85ade2842ff2031e78875`, then "track 4 sparse trust
check passed". The built ELFs in the worktree (`.lake/verified-opt/track4/{dense,sparse}`) hash to
the same two values.