# Track 4 trust boundary (dense)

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
