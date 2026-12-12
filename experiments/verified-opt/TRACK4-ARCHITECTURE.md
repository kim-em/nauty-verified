# Track 4: proof architecture (Kraken only)

Status: **decided 2026-12-12**. Owner: the track-4 workstream (`opt/track4`). Track 3 forks this design.

## 1. The theorem

The theorem is about the two ELFs built by `experiments/verified-opt/track4/build.sh`: dense `99bb6608…1408` and sparse `867f7cd0…5e78875`. For dense, in Lean (names provisional):

```lean
theorem track4_dense_correct {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (hk : k ≤ maxN) (ins : List Int) (henc : Encodes G ins)
    (σ₀ : Proc) (hσ₀ : EntryState denseElf (decimalLines ins) σ₀)
    (hstack : stackNeed n ≤ σ₀.stackBytes) :
    Eventually (Proc.step denseImage)
      (fun σ => σ.exit = some 0 ∧ σ.writes = [(1, decimalLines (expected G))]ᶜᵒⁿᶜᵃᵗ) σ₀
```

- `denseElf : ByteArray` holds the ELF's bytes, and the file's SHA-256 is recorded next to it. `denseImage := load denseElf` comes from the ELF loader model: the decoded `.text`, the initial data memory built from the `PT_LOAD` segments with `.bss` zero-filled, and the entry PC. A kernel-checked lemma shows that `load` succeeds, so the loader cannot fail vacuously.
- `EntryState` describes a Linux process entry state. `rsp` is 16-byte aligned and lies inside a mapped, writable stack of `stackBytes` bytes. Every other register and flag is arbitrary (universally quantified), with `DF = 0`. Stdin holds the bytes `decimalLines ins`, which is the text format of `io_stdio.c` and `freestanding.c` with each number followed by `\n`. The write log is empty, and so is the set of `mmap` regions.
- `Eventually` is Kraken's inductive all-paths, finite-depth predicate, used over the process step relation. It covers every resolution of nondeterminism: Kraken's `undefined` values, the length of each partial `read` and `write`, and every address `mmap` may return. Kraken faults are `False`, so the program also never faults.
- `expected`, `Encodes` and `maxN` are the same Lean definitions that the CompCert-track theorem uses. They move into a CompCert-free module (`NautyVerified/Statement/Expected.lean`, and `SparseExpected.lean` for sparse), and the existing statements re-export them.
- `stackNeed n` is an explicit function. It is affine in `n`, because the recursion depth is at most `n + 1` and every frame has a bounded size. It is an environment condition on the process stack, not a correctness hypothesis.
- Sparse has the same shape, with `SparseEncodes` and `expectedSparse`.

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`. `scripts/check_trust.sh` is extended to cover these theorems.

## 2. Strategies considered

### A. Translation validation: gcc machine code refines the pinned Clight

Under this strategy, each C function's existing Clight → HexGraphIso proof would be reused by proving, per function, that gcc's code simulates the Clight function. The simulation would need a register, stack and flat-memory correspondence with CompCert's block memory. Rejected, for these reasons:

1. **The function boundaries do not match.** gcc `-O4` inlines nauty's static helpers (`bestcell`, parts of `refine`, and others), clones functions (`filterschreier.constprop.0`, `newschreier.part.0`), vectorises loops (`sortparallel`, `targetcell`, `fmptn`, `doref`, `memset`), and unrolls, rotates and if-converts loops. A per-function simulation would therefore need correspondences from machine PCs to Clight states inside callee frames, and many-to-one loop correspondences (for example, one vector iteration against four Clight iterations). Each of these is bespoke, and each needs Clight step *inversion* (from "a Clight execution exists" to what it did). The existing logic only *constructs* executions.
2. **The memory relation is a research project in itself.** Relating CompCert `mem` (blocks, permissions, memvals with pointer fragments, `Vundef`) to Kraken's flat byte map takes a full injection theory. The Clight proofs lean on block separation everywhere, and that would have to be re-established as address disjointness anyway.
3. **The toolchains differ.** Kraken builds on `nightly-2026-09-21` and CompCert4Lean on `v4.35.0-rc3`. Option A would need both in one environment, and CompCert's Clight semantics would enter the definitions the theorem is checked against.
4. **It does nothing for track 3.** An optimised assembly routine (SWAR popcount, a different refine inner loop) no longer simulates the Clight function step by step. Track 3 would have to prove a replaced routine against a function-boundary contract anyway, and that contract is strategy B.
5. **The work is front-loaded.** No complete result appears until the generic simulation framework works for gcc `-O4` idioms. seL4's binary verification did this for gcc `-O1`/`-O2` with a team over years.

### B. Direct per-function Kraken contracts against HexGraphIso (chosen)

Each machine function gets a contract stated on Kraken machine states. The precondition is a flat-memory representation of the abstract state together with System V call conditions. The postcondition gives the abstract state that HexGraphIso's function computes, the frame (what may change) and the SysV return conditions. Callers use their callees' contracts. Indirect calls through `dispatch` use a contract bundle (§4.4).

The parts reused from the existing proof:

- **HexGraphIso's functional model, unchanged, as the specification.** It already mirrors nauty's function structure: `firstterminal`, `recover`, `classify`, `leafExit`, the refinement steps, the `Search` record and the `Dispatch`/`Ops` split.
- **NautyVerified's pure layer (`NautyVerified/Spec`, `NautyVerified/Word`).** Its invariants, fuel and termination arguments, set-word lemmas, and sparse sort and store lemmas are about HexGraphIso alone (they import nothing from CompCert). They compile under Kraken's toolchain and are imported directly.
- **The specification shapes in `NautyVerified/Proofs/*`.** These are `FunSpec`s, `SearchAt`, `SFrame`, `IsWork` and the dispatch representations. The flat contracts copy their abstract content, with the Clight `ArrayAt m chunk b ofs` replaced by a flat `ArrAt dmem w addr`.
- **The Kraken experiments.** `experiments/kraken/` contributes the SysV frame, return and callee-saved discipline and the call-site contract pattern. `experiments/optimization/standalone-proof/` contributes `embed_middle`, the layout and width lemmas, histogram, prune and recover invariants, and the target-policy reference.

### C. Finish the standalone hand-written search

Track 3 has already decided against this route (it fails the speed floor), and it is a different binary. Its invariants are mined as described in B.

### Why B reaches a complete theorem soonest

The work is linear: one contract per reachable machine function, proved bottom-up. Each contract is stable, so partial progress accumulates. There is no all-or-nothing simulation framework. In addition, **nauty.o, nautil.o and schreier.o are byte-identical in the two ELFs up to relocations.** Proofs over *symbolised* fragments (§4.2) prove the search, refinement helpers and pruning once for both variants. Only `naugraph.c` against `nausparse.c` and the two harness `main`s differ.

## 3. Trusted base

| Component | What it is | Status |
|---|---|---|
| Lean kernel | | trusted |
| Kraken x86-64 model | `Kraken.X64.Semantics` at `7e805ea`, plus the extension patch series in `experiments/verified-opt/track4/kraken/` (§5): the instruction semantics of every `.text` instruction | trusted; fuzzable against hardware or Intel SDE with Kraken's own fuzzer |
| x86-64 byte decoder | `Track4/Decode.lean`: bytes → Kraken `Instr` and length, covering the encodings in the two ELFs | trusted; differential-tested against objdump on every instruction of both ELFs, decoded both whole and per function (all 28,328 agree in address, length, operands and branch target; `decoder-check/run.sh`), plus rejection tests. It accepts only the encodings that occur, and rejects everything else |
| ELF loader model | `Track4/Elf.lean`: ELF64 header and `PT_LOAD` → code (R E segment, decoded), writable data memory (RW segments, `.bss` zero), read-only memory (R segments, Kraken's `MachineData.rom`, where loads fall back and stores fault), entry PC. Code is in neither memory, so loads and stores to it fault | trusted (short, audited definition) |
| Process and OS model | `Track4/Proc.lean`: `syscall` dispatch for `read(0)`, `write(fd)`, `mmap(anon, private, rw)` and `exit`. Reads and writes may be partial (any length from 1 up to the requested and available length); `read` returns 0 at EOF. `mmap` returns a fresh, page-aligned, zero-filled region disjoint from every mapped byte and from the code. `syscall` clobbers `rcx` and `r11` (any values). No signals, no `EINTR`, no resource exhaustion: `mmap` succeeds. | trusted; named environment assumptions |
| Stuttering | Kraken has no successor rule for an address where no decoded instruction starts: such a step leaves the state unchanged. The process then never exits, so it cannot satisfy the theorem's conclusion; the property is conservative | consequence of the model, documented |
| Entry state | `EntryState`: SysV process entry (§1), a stack of `stackBytes` mapped bytes below `rsp`, condition `stackNeed n ≤ stackBytes` | trusted; named environment assumption |
| Text I/O encoding | `decimalLines`: each number in decimal, `-` for negatives, followed by `\n` | part of the specification |

Not trusted: gcc, binutils, `llvm-objdump` (used only for untrusted extraction and cross-checks), the symbolisation and extraction scripts, CompCert4Lean (not used), and the C sources (the theorem is about bytes).

## 4. Proof structure

### 4.1 Layers

1. **L0, semantics.** `Proc`, `Proc.step`, the loader and the decoder. The kernel checks `load denseElf = some denseImage` once, by decoding per function.
2. **L1, chunks.** The loader decodes `.text` in pieces, one per function (`load elf splits`; any split that loads is sound, see `Track4/Elf.lean`), so the decoded program is literally `chunk₀ ++ (chunk₁ ++ …)`. The decoder writes calls and out-of-function jumps with their machine displacement (`.rel (.int64 d)`) and in-function branches with labels, so every chunk is a closed Kraken program. Per-function proofs run `kstep` on their chunk under the layout the whole program induces on it, and Kraken's `Eventually.append_left`/`append_right` transfer them to the whole program (`Track4/Chunk.lean` relates the addresses). Calibration: on a 13k-directive program, `kstep` directly on the whole program costs about 0.3 s of kernel time per instruction and 2.2 s per label resolution, and `decide` on whole-program layout facts times out; on an 8-directive chunk the same steps cost 13 ms, and the transfer 0.3 s. Kernel-checked decoding of all 77 dense chunks takes 82 s.
3. **L2, the contract library.**
   - `ProcSpec img entry ra Pre Post` (`Track4/Contract.lean`): from `entry` under `Pre` (which includes Kraken's `SysV.Call`, so `ra` is on top of the stack), every execution of the process returns to `ra` without exiting, with `Post` relating the operating-system state and machine before and after (Kraken's `SysV.Ret`: callee-saved registers, `rsp + 8`, `DF`, the frame). Procedures without system calls are proved in Kraken's `step1` on their chunk and lifted (`ProcSpec.of_step1`, `Track4/Lift.lean`); `malloc`, `nv_read`, `nv_write` and their callers are proved at the process level, with `eventually_syscall` (`Track4/Syscall.lean`) for the `syscall` instructions and `ProcSpec.call` for calls.
   - Flat representation predicates: `ArrAt dmem w a (vs : List Int)`, `SetwordsAt`, `GraphAt`, `PartitionAt`, `SearchAtF` (copied from the abstract part of `SearchAt`), disjointness, and the frame.
   - A cut-point rule (a multi-cut-point `tailrec_loop`) and a symbolic executor for straight-line blocks on top of Kraken's `sym`/`kstep`.
4. **L3 to L6, functions, bottom up.**
   - leaves: `nextelement`, `memset`, `memcpy`, `calloc`/`nauty_zalloc`, `orbjoin`, `fmperm`, `fmptn`, `breakout`, `shortprune`, `longprune`, `permset`, `isautom`, `testcanlab`, `updatecan`, `cheapautom`, `targetcell`, `sortparallel`;
   - `refine`, `refine1` and `doref`;
   - `maketargetcell`, `firstpathnode0` and `othernode0` (mutual recursion, on the measure in `NautyVerified/Spec/SearchInf*`);
   - `nauty`, `densenauty` and `sparsenauty`.
5. **L7, the harness.** `nv_read` and `nv_write` against the stdin and stdout model (decimal parsing and printing, buffering, flush), `main`, `nv_start`, `exit`, and `_start`.
6. **L8, the end-to-end theorem.** It composes everything from `EntryState` and audits the axioms.

### 4.2 Why symbolised fragments

The contracts are stated over label-based fragments with a parametric `WellFormedLayout` wherever that costs nothing, which is Kraken's native style. The same proof then serves:

- both ELFs, for the shared `nauty.o`, `nautil.o` and `schreier.o` code;
- track 3's maintained assembly source. Changing one routine changes that routine's fragment and contract proof only. The other fragments are syntactically unchanged, so their proofs are reused after the L1 agreement lemma is re-run for the new ELF.

### 4.3 Floating point

Scalar double arithmetic occurs only in `nauty()` (the statistics initialisation, `grpsize1 = 1.0`) and in `firstpathnode0` (the `grpsize1 *= …`, `grpsize1 >= 1e10` normalisation). It also occurs in unreachable code (`grouporder`, `writegroupsize`, `ran_init_time`, `extra_level`). None of the eight reported statistics is the group size: they are `numorbits`, `numgenerators`, `numnodes`, `numbadleaves`, `maxlevel`, `tctotal`, `canupdates` and `errstatus` (see `expected`), and nauty never reads `grpsize1`/`grpsize2` to make a decision. The extension gives the SSE2 scalar double operations a deterministic semantics in Kraken's Float32 style (Lean `Float`). The proofs never evaluate them: `comisd` branches are case-split, and both arms reach the same abstract state with `grpsize1`/`grpsize2` existentially quantified in the frame.

### 4.4 Dispatch

`nauty()` copies `dispatch_graph` or `dispatch_sparsegraph` (`.data`) into the `dispatch` global and calls through it. The search contracts take a *dispatch bundle*, which holds the contracts of `isautom`, `testcanlab`, `updatecan`, `refine`, `cheapautom`, `targetcell`, `freedyn`, `check` and `init` at the stored addresses. This mirrors `NautyVerified.Proofs.Dispatch.DispatchRep`. The dense and sparse instances are proved from the per-variant routines.

### 4.5 Reachability

The proof only executes reachable code, so unreachable functions need decoding but no proof. These include Schreier (`options.schreier = FALSE`), `writeperm`, `writemarker` and `itos` (`writeautoms`, `writemarkers` off), the error paths through `alloc_error` and `fprintf` (allocation succeeds), and `hlt`. The guards are discharged from the options block in `.data` and from the contracts.

## 5. Phase 2: Kraken extensions

The extensions form a patch series against `7e805ea` in `experiments/verified-opt/track4/kraken/`, with one commit per instruction family. They are written in upstream style (semantics, parser/elaborator, printer and tests), and `setup.sh` applies them to a fresh checkout. They cover every census gap, including those in unreachable code, because the decoder must decode all of `.text`:

- sign extension: `cltq`, `cltd`, `cwtl` (`cqto` is included for completeness);
- `bts` (memory or register, immediate or register index);
- `syscall` as an instruction that hands control to the environment: `Effects` gains a constructor `syscall (s : MachineData) (k : MachineData → Effects)`, where `s` already has `rcx` and `r11` replaced (any `r11`). Kraken's own `run` and `All` treat it as a fault, and the process layer (`Proc.Sys`) interprets it. `hlt` does not occur in the reachable code and decodes to `unimplemented`;
- read-only memory: a `MachineData.rom` field. Loads that miss `dmem` read it, and stores to it fault through the existing `nonmem_store`, so existing store proofs need no new side conditions;
- SSE integer: `pxor`, `por`, `pand`, `pandn`, `movd` and `movq` (register, memory and xmm), `movddup`, `psrldq`, `pinsrq`, `pminsd`, `pabsd`, `pcmpeqd`, `psubd`, `psubq`, `paddq`, `pcmpgtq`, `pblendvb`, `pmovsxdq`;
- SSE2 scalar double: `movsd`, `addsd`, `subsd`, `mulsd`, `divsd`, `comisd`, `cvtsi2sd(q)`, `cvttsd2si`;
- the indirect-branch `*` syntax in the AT&T parser.

## 6. Estimates (dense; sparse adds roughly 35%, since the search and nautil code are shared)

Status (2026-12-12): L0 is done (`dense_load`, the whole-program layout and per-chunk transfer, `Track4/Dense/`), and so is the first contract: `nextelement`, 58 instructions, 737 lines, about 2.5 s of kernel time (`Track4/Fn/`). Kernel time is negligible. The cost is proof engineering, at about 13 lines per instruction for a leaf with a loop. The reusable pieces for the next proofs are `WordsAt`, the load lemmas, the bsr lemmas, and the block-lemma pattern in `Track4/Fn/Nextelement.lean`.

| Piece | Estimate |
|---|---|
| Kraken extensions, with tests | 1–2 days |
| Decoder, loader, process model, differential tests | 2–3 days |
| L1 symbolisation and kernel agreement | 1–2 days (kernel performance is the risk) |
| L2 contract library and automation | 3–5 days |
| Leaves (≈1,000 instructions) | 1 week |
| `refine`, `refine1`, `doref`, `targetcell`, `sortparallel` (≈4,300) | 2–3 weeks |
| Search: `firstpathnode0`, `othernode0`, `nauty` (≈2,300, plus recursion and dispatch) | 2–3 weeks |
| Harness and I/O, end-to-end composition | 1 week |

That is roughly 8–10 agent-weeks for dense. The work parallelises by function once L2 is stable.
