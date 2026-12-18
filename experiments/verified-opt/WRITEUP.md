# Verified optimization of nauty: cross-track write-up

Status: **final**. The experiment is wrapped up (decision 15), and every owner decision is resolved.
Every number cites its source. The citation keys,
commit shas and log paths are in the appendices.

## 1. Summary

nauty is Brendan McKay's program for canonical labelling and automorphism groups of graphs.
This repository already proves that one particular build of nauty 2.9.3 is correct. CompCert4Lean
compiles the unmodified C, and on every valid input the resulting program writes exactly what
HexGraphIso, a functional model of nauty in Lean, says it should write. The experiment described
here asks how fast nauty can be made when every faster version must carry the same end-to-end
proof [P:7-9].

Four routes ("tracks") were tried in parallel, each for the dense and the sparse variant of
nauty. The baseline, track 4, is nauty compiled the way its own `configure` recommends, with the
compiled bytes proved correct directly. Against it, the fastest proved builds are:

| Variant | Fastest proved build | Wall time vs track 4 (paired geomean / total) | Source |
|---|---|---|---|
| dense | track 3 iteration 16 (pure assembly) | 3.223× / 4.466× | [B53] |
| dense | track 2 check42 (CompCert C plus proved assembly routines) | 3.130× / 4.427× | [B53] |
| dense | track 1 G1 (proved C, compiled by a trusted gcc) | 2.006× / 2.681× | [B53] |
| sparse | track 3 sparse iteration 9 | 1.337× / 1.604× | [B52] |
| sparse | track 2 check36 | 1.253× / 1.508× | [B52] |
| sparse | track 1 G1 | 1.149× / 1.299× | [B52] |

Every one of these is a whole-process measurement (start-up, input parsing, search and output),
because that is exactly what the theorems cover. Each build has a theorem whose axioms are only
Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

The proofs did more than certify. Four times, a hand-written routine passed every output test on
the benchmark corpus and was still wrong on inputs the specification allows. Only the proof
attempt found the problem (section 7). A fifth, latent defect was found the same way and is
unreachable in the shipped program.

Both of the fastest tracks reached a plateau: every remaining idea was measured below the 1.02×
bar used to decide whether a change is worth a proof round (section 9). A verified optimizing
compiler and a buffer-based I/O model are left as future work (section 10).

## 2. Terms

- **nauty, dense and sparse.** nauty has two graph representations. *Dense* (`densenauty`)
  stores adjacency as bit rows; *sparse* (`sparsenauty`) stores neighbour lists. They are
  separate programs with separate specifications [P:17].
- **HexGraphIso.** A Lean library that defines nauty's search (refinement, individualization,
  pruning, backjumping, orbit and generator bookkeeping) as Lean functions, and proves that its
  output is an isomorphism invariant, a generating set of the automorphism group, and so on.
- **`expected G`.** HexGraphIso's output for the coloured graph `G`: the generators in discovery
  order, the canonical labelling, the orbits, the canonical graph and eight statistics. A
  program is correct only if its *entire ordered output* equals `expected G`. A different valid
  canonical form or generating set counts as a failure, so every build must reproduce nauty
  2.9.3's exact choices [P:16]. Sparse uses `expectedSparse G` [T4T].
- **CompCert4Lean.** A port of the CompCert verified C compiler to Lean. Its correctness theorem
  says that the generated x86-64 assembly preserves the behaviour of the C program.
- **Kraken.** A Lean model of x86-64 instruction semantics with a decoder, used here pinned at
  commit `7e805ea8` [P:41]. Proofs "under Kraken" are about what the machine does with specific
  bytes.
- **ELF.** The executable file. Several theorems below are about one ELF, identified by its
  SHA-256 hash.
- **Trust base.** What a reader must believe without proof for a theorem to say something about
  the real program: the Lean kernel, models of the machine and the operating system, and any
  tools whose output is not checked.
- **Frame.** One admitted measurement of the benchmark, rendered as one frame of an animated
  cactus plot. A frame admits only proved builds [P:76-77].
- **Gate.** The go/no-go test for spending proof effort on a candidate: at least 1.02× fewer
  user-mode cycles than the previous proved build, on both the total and the paired geometric
  mean, at three link alignments (+0, +16 and +48 bytes of padding) [T2N §5].
- **Paired geomean / total.** For each of the 149 corpus instances, the ratio of track 4's
  median time to the entrant's; the geometric mean of those ratios is the *paired geomean*. The
  *total* ratio is track 4's summed time over the entrant's. Above 1 means faster than track 4
  [P:131], [B0].
- **E6 negative test.** A tampering check: a moved symbol, flipped bytes or a corrupted
  instruction in the ELF must be rejected by the extraction scripts or by the Lean kernel
  [T2N §2].

## 3. The specification every build meets

The specification is the existing harness contract and is the same for every track [P:13-21].

- **Domain.** A loopless undirected coloured graph with `0 < n ≤ 65536` vertices and at most
  65536 colours, given as input text that encodes it. Non-discrete starting partitions are
  included, so the full search (refinement, individualization, recursion, pruning,
  backjumping) is covered.
- **Conclusion.** Every execution consistent with the input terminates with exit status 0, and
  its whole write trace equals the rendering of `expected G`.
- **Artifact identity.** Each theorem is about one concrete artifact. For tracks 2–4 it is the
  linked ELF. For track 1 it is the compiler input (and, for the CompCert build, its output).
- **Axiom audit.** Each end-to-end theorem depends only on `propext`, `Classical.choice` and
  `Quot.sound`.
- **Not counted as complete:** a theorem with hypotheses that supply correctness, a proof that
  covers only discrete partitions, agreement on a test corpus, or a proof about a different
  binary from the one measured [P:21].

Environment assumptions (machine model, decoder, loader, system calls, ABI) are allowed only as
named definitions listed in the track's trust document, never as theorem hypotheses [P:21].

## 4. The four tracks

Tracks 1–3 are progressive: each first proved its starting artifact, then iterated, and every
iteration re-established the complete theorem for the new artifact. Track 4 is a fixed point:
one artifact, one proof [P:25].

### 4.1 Track 4: nauty as its author ships it (the baseline)

- **Artifact.** nauty 2.9.3's unmodified sources, compiled with `gcc -O4 -mpopcnt
  -DWORDSIZE=64`, which is what nauty's `./configure --enable-generic` selects on the benchmark
  host. On this host gcc 11.5.0 defaults to x86-64-v2 [P:190], [B:Track 4]. The harness is
  compiled the same way and linked statically against a small freestanding layer instead of
  libc. Dense ELF `99bb6608…`, sparse ELF `867f7cd0…` [B0].
- **Theorems.** `Track4.Final.dense_elf_correct` and `Track4.Final.sparse_elf_correct`: the ELF
  bytes load to an image, and from every Linux entry state of that image, over every choice the
  kernel may make, the process exits 0 having written exactly `decimalLines (expected G)` to
  standard output [T4T].
- **Proof method.** A direct Kraken contract for each reachable function against HexGraphIso's
  functional model, composed up to `main` and `_start` [P:203-204]. Every unreached call site is
  discharged inside the contract of its caller, never taken as a premise [T4T].
- **Trust base** [T4T]:
  - the Lean kernel;
  - Kraken at `7e805ea8` plus five patches that add instructions the ELF uses (sign extension,
    `bts`, `syscall`, SSE integer and scalar double operations) and read-only memory. The
    patches were written by an AI agent and are reviewed only by the track-4 tests, not yet by
    Kraken's maintainers;
  - the byte decoder `Track4/Decode.lean`, checked against objdump but trusted;
  - the ELF loader model `Track4/Elf.lean` and the process model `Track4/Proc.lean` (`read`,
    `write`, anonymous `mmap`, `exit`);
  - the statement `Track4/Statement.lean`;
  - four named assumptions: no signals, `mmap` succeeds, the stack is at least `stackNeed n`
    bytes (dense `160n + 2128`, sparse `160n + 2664`), and the direction flag is clear at entry.
  - gcc, the assembler and the linker are **not** trusted, because the theorem is about the
    bytes they produced.

  Track 4's check script still obtains the ELF hash by reassembling the bytes from the Lean
  source text (`elf_from_lean.py`); see section 8.1.

### 4.2 Track 3: pure assembly, Kraken only

- **Artifact.** A static x86-64 ELF with no C anywhere. It talks to the kernel only through
  system calls [P:50].
- **Starting point.** A speed floor applied: track 3 had to start at least as fast as track 4.
  An existing hand-written assembly search was measured at 0.319× track 4 (paired geomean) and
  rejected [B:Exploration]. Track 3 instead started from track 4's own `gcc -S` output, which
  reassembles byte for byte, with track 4's proof unchanged [P:57], [P:570-573]. Frame 23
  measured dense iteration 0 at 1.000× track 4 [P:616-618], and frame 39 measured sparse
  iteration 0 at 1.000× [P:1170-1178].
- **Iteration loop.** Track 4's code layout is frozen so every existing proof still applies. New
  routines go into a free region (the unreachable Schreier and random-number code, removed) and
  are reached by repointing dispatch-table entries or, under the amendments called 2a and 2b,
  by rewriting only the 32-bit relative offsets of existing `call`, `jmp` and conditional-jump
  instructions [P:575-577], [P:1143], [P:1629-1632]. Each new routine is proved against the
  unchanged contract of the routine it replaces. Many keep a fallback jump to the old proved
  routine for cases they do not handle.
- **Theorems.** `Track3.dense_elf_correct` and `Track3.sparse_elf_correct`, aliases of track 4's
  final theorems, now about the track-3 bytes [T3T].
- **Trust base.** Track 4's, unchanged, plus one trusted tool since step D (section 8.1):
  `readElf` in `track4/check_trust.lean`, which reads the ELF bytes from the kernel-checked term
  [T3T]. The assembler, linker and build scripts are not trusted.
- **Final artifacts.** Dense iteration 16, ELF `fdc25843…`; sparse iteration 9, ELF `49933eab…`
  [T3T], [T3H §d].

### 4.3 Track 2: CompCert C plus proved assembly routines

- **Artifact.** One linked ELF. Most of nauty is C compiled by CompCert4Lean; selected hot
  routines are hand-written x86-64 assembly [P:38].
  - Dense replaces `nextelement`, `refine_cells`, `refine_trivial`, `refine_core`,
    `bestcell_core`, `isautom_core`, `permset_core`, `cheapautom` and `nv_put_core`.
  - Sparse replaces `nextelement`, `refine_sg_pure`, `bestcell_sg_core`, `isautom_sg_core`,
    `cheapautom_sg` and `nv_put_core` [T2N §1].
- **Proof method.** The theorem is stated at the CompCert assembly level. Each replaced routine
  is a CompCert *external function* whose behaviour is defined by Kraken's execution of its
  linked bytes. A proved bridge relates each call to native execution under a small System V
  ABI model [P:46]. The C side's existing whole-program proof is re-targeted to the program with
  those externals.
- **Theorems.** `NautyVerified.Hybrid.densenauty_track2` and
  `NautyVerified.Hybrid.Sparse.sparsenauty_track2`, with `_correct`, `_shim_calls_ok` and
  `_reference_exists` companions [T2N §1].
- **Trust base, E1–E7** [T2N §2], [T2T]:
  - E1 the Lean kernel (with the olean cache's soundness argument from check42 on; the final run
    did not use the cache);
  - E2 CompCert4Lean (C frontend semantics, memory model, x86-64 Asm semantics, expansion,
    printer); all nauty C in the ELFs goes through it;
  - E3 the system assembler and linker, which also apply 64-byte function alignment;
  - E4 the static freestanding runtime (track 1's G1 `start.S` and `nv_rt.c`, pinned by hash),
    the Linux system calls `read`, `write`, `mmap` and `exit_group`, and the kernel's ELF loader;
  - E5 Kraken at `7e805ea8`, **unpatched**, unlike tracks 3 and 4;
  - E6 extraction of the routines' bytes from the linked ELF, checked by `rfl` against the
    proved programs, with negative tests;
  - E7 the ABI realization model (`Abi.lean`, about 60 lines).
- **Final artifacts.** check42: dense `6e2002d3…`, sparse `30e7068e…` (sparse unchanged since
  check36) [T2N header].

### 4.4 Track 1: optimized C, with two builds

Track 1 optimizes nauty's C itself and proves each version through CompCert4Lean [P:29-33].
Partway through, the owner redefined how it runs [P:1189-1202]: in the owner's words, track 1
should be "something that can be proved, via compcert4lean, a refinement proof, and the existing
proofs about Lean, to be correct. But I'm then perfectly happy to trust gcc at runtime for now.
This experiment is explicitly *not* about an optimizing compiler; a verified optimized compiler
comes later, but not today." So track 1 has two builds.

**The CompCert-compiled build** (frozen at the `blk` milestone).
- **Theorems.** The compiled-binary family (`*_binary_correct` and companions): a
  hypothesis-free compilation equation for the candidate sources, then "every behaviour of the
  compiled assembly terminates and writes `expected G`" [P:30], [T1 "CompCert backend chain"].
  Fifteen end-to-end theorems, all on the standard axioms [T1 "CompCert backend chain"].
- **Trust base.** The repository's existing boundary [docs/trust.md]: the Lean kernel, CompCert's
  C frontend, CompCert4Lean's x86-64 assembly semantics, expansion and printer, the assembler
  and linker, the linking model `Source/Link.lean`, the I/O shim and its volatile-buffer
  assumption, and CompCert's memory model. The 64-byte alignment script
  `scripts/align_functions.py` sits in the trusted print-and-assemble step [P:480].
- **Artifacts.** Dense `8881f667…`, sparse `2d20e199…`, frozen under the local tag
  `track1-blk-backend` (`5a02aae0`) because regenerating the backend certificates cost hours per
  C change [T1], [P:1226-1229].

**The gcc-compiled build** (the primary track-1 entrant).
- **Theorems.** `densenauty_source_correct` and `sparsenauty_source_correct` in
  `Statement/Source.lean`, with `_shim_calls_ok` and `_reference_exists` companions. They say
  that every behaviour of the Clight program, which CompCert4Lean's own verified front-end
  passes (SimplExpr, SimplLocals) produce from the C, terminates with exit 0 and writes the
  expected text [T1 "gcc runtime (milestone G0)"]. *Clight* is CompCert's intermediate C
  language in which expression evaluation order has been fixed.
- **Build guard.** `scripts/build_gcc.py --check` re-parses the preprocessed C with CompCert's
  frontend, requires the result to be byte-identical to the Csyntax JSON the proofs read, then
  compiles exactly that preprocessed text with gcc 11.5.0. It also checks 662 `_Static_assert`s
  on struct layout [P:1217-1221].
- **Flags.** `-O4 -mpopcnt -fwrapv -fwrapv-pointer -fno-strict-aliasing -ffp-contract=off`, plus
  `-funroll-loops` since round 2 under gcc. The semantic flags make gcc define the cases that
  CompCert's semantics defines and ISO C does not [T1 "Flags"].
- **Trust base** [T1 "Trusted for the gcc-runtime build", "What replaces glibc"]: the Lean
  kernel; CompCert's C frontend; gcc 11.5.0 at these flags, including the assumption that gcc's
  evaluation order for unsequenced operands has the same effect as SimplExpr's; the `_Float`
  typedef filter; the I/O shim's volatile-buffer assumption; CompCert's memory model (allocation
  never fails, the stack is unbounded, so `ulimit -s` is assumed sufficient). For the static G1
  ELFs, `start.S` and `nv_rt.c` plus the Linux system calls and kernel loader replace glibc.
  CompCert4Lean's backend is not used and not trusted.
  - Decision 10 (resolved): the Clight-level theorem is enough; no C-semantics (Csem) proof.
    Evaluation order is part of trusting gcc at run time, and gcc `-Wall` cleanliness is
    recorded as informal evidence [decision 10].
- **Artifacts.** G1 static ELFs: dense `9be4336b…`, sparse `c4cc123e…` [P:1500-1503].

### 4.5 Trust bases side by side

| | Track 1 (CompCert) | Track 1 (gcc, G1) | Track 2 | Track 3 | Track 4 |
|---|---|---|---|---|---|
| Lean kernel | yes | yes | yes | yes | yes |
| CompCert C frontend | yes | yes | yes | — | — |
| CompCert4Lean backend semantics and printer | yes | — | yes | — | — |
| gcc | — | yes, at run time | — (runtime only, see note) | — | not trusted |
| assembler and linker | yes | yes | yes | not trusted | not trusted |
| Kraken model and decoder | — | — | pin, unpatched, for the replaced routines | pin + 5 patches, whole program | pin + 5 patches, whole program |
| ABI bridge model | — | — | yes (E7) | — | — |
| ELF loader and process model | — | kernel loader (informal) | kernel loader (informal) | `Elf.lean`, `Proc.lean` | `Elf.lean`, `Proc.lean` |
| runtime start code and allocator | glibc | `start.S`, `nv_rt.c` | `start.S`, `nv_rt.c` | none (proved) | none (proved) |

Note: no nauty C in track 2 goes through gcc. The system C compiler and binutils are trusted for
track 1's G1 runtime (`start.S`, `nv_rt.c`), which track 2 links [P:1933].

**CPU requirements.** Each theorem is about a specific x86-64 feature set, and each trust note
must state it [P:1656-1659]:
- track 4 and track 3: x86-64 with gcc's x86-64-v2 default plus POPCNT [B:Track 4], [T3T rows
  8–16];
- track 1: built with `-mpopcnt` [P:1658];
- track 2 dense: POPCNT, LZCNT (ABM), AVX, BMI1 and BMI2; track 2 sparse: AVX, BMI1 and BMI2.
  On a CPU without LZCNT, `lzcnt` silently decodes as `bsr` and gives a different result
  [T2N §2], [T2T];
- the benchmark host has bmi1, bmi2 and popcnt [P:1659].

## 5. How each build is proved equal to `expected G`

All four tracks end at the same mathematical object, HexGraphIso's `expected G`, by different
routes.

- **Track 1** proves the C program correct in CompCert's semantics against HexGraphIso's search,
  reusing the repository's existing refinement proofs. Each optimization changes the C,
  regenerates its Csyntax, and re-proves only the functions it touches [P:33]. The CompCert build
  then composes with CompCert4Lean's correctness theorem through a kernel-checked compilation
  equation; the gcc build stops at Clight and trusts gcc.
- **Track 2** keeps track 1's C proof for everything that stays C. Each replaced routine needs
  three things: a Clight proof that the C it replaces satisfies a *footprint specification*
  (what it reads, writes and returns); a Kraken proof that the linked bytes realize that
  specification for every input in its domain; and the bridge lemma that ties the two at the
  call [T2T "What is proved rather than trusted"]. Preconditions such as "these regions hold
  plain bytes" are proved from reachable states, not assumed.
- **Track 4** proves a Kraken contract for each reachable function (the design estimated about 60 for
  dense, more for sparse) against HexGraphIso's model, then composes them through the search recursion (a mutual
  induction over search nodes) up to `main` [P:207], [P:486-503], [T4T].
- **Track 3** inherits track 4's composition. Each iteration replaces a routine with new code in
  the free region and proves the new code against the *unchanged* contract, so the statement and
  the final composition files stay byte-identical. The coordinating agent checked, at every
  merge, that the diff of `Statement`/`Final` was empty apart from hashes [P:874], [P:939].

**Process rules applied to every accepted build** [P:76-77], [P:1882-1893]:
- the trust story comes first: no optimization until the starting artifact is fully proved;
- one full trust check per candidate, in a clean checkout at the proof commit, printing the
  axioms of every end-to-end theorem and failing on `sorry` or any non-standard axiom;
- the full 149-instance output check, byte for byte against HexGraphIso's expected output;
- E6 tampering tests on new code (track 2 throughout; track 3 from iteration 13);
- every measurement under a shared lock, so that no two benchmarks overlap [P:1920].

## 6. Results

### 6.1 Benchmark

- **Corpus.** 149 instances in 24 families: hex-dev's 333-graph comparison corpus plus the 64
  bliss benchmark graphs, trimmed so that track 4 takes 10–20 s per variant and every instance
  takes 5 ms to 5 s. The same graphs are used for dense and sparse; input and expected-output
  hashes are pinned in `corpus/manifest.json` [P:188], [B:Corpus].
- **Runner.** `bench.py` runs each observation as a fresh process pinned to one CPU, checks exit
  status 0, empty standard error and the SHA-256 of the whole output, and interleaves entrants
  in position-balanced orders. Each frame takes at least 6 rounds and plots the per-instance
  median [B:Runner].
- **Host.** AMD EPYC 9R14 (Zen 4), a shared 192-core machine [B0]. Load varied; frames record it
  and fall back to more rounds under load. Compare entrants only within one run [P:1025].

### 6.2 Final numbers

Dense, frame 53 (14 rounds, load average 73 falling to 53, track 4 total 14.01 s) [B53]:

| Entrant | Total wall | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| track 3 iteration 16 | 3.14 s | 3.223×, 4.466× | 3.721×, 4.711× |
| track 2 check42 | 3.17 s | 3.130×, 4.427× | 3.583×, 4.674× |
| track 3 iteration 15 | 3.27 s | 3.092×, 4.280× | 3.546×, 4.499× |
| track 2 check36 | 4.04 s | 2.569×, 3.472× | 2.834×, 3.614× |
| track 1 G1 (gcc, static) | 5.23 s | 2.006×, 2.681× | 2.127×, 2.753× |
| track 1 p2h (gcc, dynamic) | 5.31 s | 1.874×, 2.640× | 2.108×, 2.757× |
| track 4 (proved) | 14.01 s | 1 | 1 |

Head to head in frame 53, iteration 16 is 1.030× faster than check42 by geomean and 1.009× by
total (cycles 1.039× and 1.008×) [B53]. One frame earlier, check42 led iteration 15 [B52]. The
two tracks are within a few percent of each other.

Sparse, frame 52 (14 rounds, load average 52–55, track 4 total 2.79 s) [B52]:

| Entrant | Total wall | Wall vs track 4 (geomean, total) | Cycles vs track 4 (geomean, total) |
|---|---:|---:|---:|
| track 3 sparse iteration 9 | 1.74 s | 1.337×, 1.604× | 1.475×, 1.717× |
| track 3 sparse iteration 8 | 1.81 s | 1.299×, 1.539× | 1.421×, 1.633× |
| track 2 check36 | 1.85 s | 1.253×, 1.508× | 1.376×, 1.620× |
| track 2 check34 | 1.94 s | 1.215×, 1.442× | 1.311×, 1.538× |
| track 1 G1 (gcc, static) | 2.15 s | 1.149×, 1.299× | 1.217×, 1.363× |
| track 1 unr (gcc, dynamic) | 2.23 s | 1.002×, 1.253× | 1.176×, 1.362× |
| track 4 (proved) | 2.79 s | 1 | 1 |

Sparse is not re-measured in frame 53, because no sparse ELF changed [B53].

Reference points:
- **HexGraphIso itself**, compiled natively, is far slower: frame 0 measured dense 0.057× (148 of
  149 solved; `tree3072` timed out at 30 s) and sparse 0.059× of track 4 by paired geomean [B0].
- **Stock CompCert**, nauty's unmodified C through CompCert4Lean, started at 0.625× (dense) and
  0.517× (sparse) of track 4 [B0].
- **Track 1's CompCert build** at blk, its last CompCert milestone, measured 1.391× / 1.828×
  dense in frame 37 [P:1078-1084] and 0.898× / 1.036× sparse in frame 39 [P:1174-1178].

### 6.3 Figures

- Dense, frame 53: [figures/dense/frame-53.png](figures/dense/frame-53.png).
- Sparse, frame 52: [figures/sparse/frame-52.png](figures/sparse/frame-52.png).
- Animations of every frame: [figures/dense.gif](figures/dense.gif),
  [figures/dense.mp4](figures/dense.mp4), [figures/sparse.gif](figures/sparse.gif),
  [figures/sparse.mp4](figures/sparse.mp4). Captions per frame are in
  [figures/summary.json](figures/summary.json).

A cactus plot puts instances solved on the x-axis and per-instance time (log scale) on the y-axis;
each curve is a track's current best proved build, track 4 is grey, HexGraphIso dashed [B:Plots].

### 6.4 Observations from the run

- **Static linking mattered for wall time.** Track 1's first gcc builds were dynamically linked
  against glibc. On sparse they were 1.015× track 4 by wall geomean but 1.174× by user cycles,
  because process start-up dominates small instances [P:1475]. Static linking (G1) gained 1.128×
  wall geomean on sparse with flat cycles [P:1505]; track 2 adopted the same runtime at check29a
  [P:1602-1610].
- **A micro-architecture fact moved a proved routine by 7%.** On this Zen 4 host `bsr` is slow
  and `popcnt` fast. Rewriting track 3's `isautom` to find the lowest set bit with
  `popcnt(x ^ -x)` gained 1.083× total / 1.069× geomean in cycles [P:1725], [P:1728].
- **Trusted I/O changed once.** Frame 15 replaced the trusted libc I/O with a buffered trusted
  provider; from frame 18 on all parsing and formatting is verified C over a minimal shim.
  Frames before and after frame 15 are not comparable on I/O [P:384-393], [P:447-449].

## 7. What the proofs caught

In each of the four numbered cases, the outputs on the 149-instance corpus (and on track 2's 214
replayed graphs) were already correct. Only the proof attempt found the problem [T2N §3].

1. **Track 2, check31, sparse hit loops.** An odd degree was counted with `incl %ecx`, and the
   loop closed with `subl $2; jg`. For degree `d = 2^31 - 1` the count reaches `0x80000000`, so
   the signed `jg` exits after one neighbour. The frozen specification allows such a degree, so
   the proof could not be finished. Fix: `jg` → `ja`, same layout, gain unchanged. Lesson: use
   unsigned back-edge tests for counts, and do not weaken a specification to fit the code
   [T2N §3], [P:1708].
2. **Track 2, check34, `nv_put_core`.** Two loop exits compared raw native pointers with the
   unsigned conditions `jb`/`ja`. This is wrong when a memory block wraps at `2^64`, and the ABI
   model allows any 64-bit placement. Fix in assembly only (`js` on a bounded difference, `jne` on
   an exact-step pointer), with no weakening of the ABI model. Rule since then: never compare
   native pointers with ordered conditions in a Kraken-proved routine [T2N §3], [P:1748].
3. **Track 3, dense iteration 14, `t3_iaex` phase 2A.** The loop exited on an ordered pointer
   compare. Counterexample from the proof agent: `M = 2`, `n = 128`, the permutation swaps 64
   and 65, the only edge is {0, 64}, and the graph block sits at `2^64 - 16`. The loop exits early
   and returns TRUE where `isautom` is FALSE. Fixed by comparing the row index (EW4); the contract
   stayed frozen. Rule: review pointer compares before every gate [P:1817], [T3T row 14].
4. **Track 3, sparse iteration 9, `t3s_cheapautom2`.** When the 8-lane block skip landed exactly
   on `i = n` (for example `n = 8` with a discrete partition), it read `ptn[n]`, out of bounds,
   and could return a wrong result. Fixed by re-checking the index bound after the stride. Rule:
   re-check the bound after every stride in unrolled or block-skip loops [P:1820], [T3H].
5. **Latent defect, track 3 dense iteration 15, `t3_nvw` (unreachable).** On its own, `t3_nvw`
   would print `x = 0` wrongly when the output length is at most 65504, because `bsr` of 0 leaves
   its destination register unchanged. It is unreachable: the caller `t3_nv_write` prints
   `0 ≤ x ≤ 9999` itself whenever the length is at most 65528, and `t3_nvw` hands lengths above
   65504 to the old routine. The proof records this as a caller invariant:
   `Track3.NvWrite.w_entry` (`Fn/T3NvWrite/Body.lean`) proves it on both fallback branches, and
   `Track3.NvWrite.nw_fallback_pre` (`Fn/T3NvWrite/Spec.lean`) turns it into the precondition
   "`x ≠ 0` or `65504 < L`" of `Track3.Nvw.v_body`. The assembly was left unchanged. Any change
   to either threshold must revisit this, and the proof will force it [P:1912], [P:1915],
   [T3T row 15].

**Earlier and related cases.**
- Before the numbered list began, track 3's dense iteration 6 design (CT3) was found unsound by
  a Lean-evaluated counterexample during proof: loading a cell end from `count[split1 + 1]` is
  wrong when `split1` is not a cell start, which the contract allows. The code was never landed;
  it was fixed with a guarded load and a scan fallback [P:1021-1027].
- Track 2's proofs also forced `leal` → `leaq` in the shellsort gap, `jae` → `je` on a 32-bit or
  pointer wrap, and exposed a contract that was false at `n = 0` [T2N §3].
- Checking models against traces before freezing found that `elen` is never set by the harness,
  that hit and cell counts wrap at 32 bits, depth bounds on the queue and sort stack, and that
  `lab` must be injective [T2N §3].

## 8. Trust details and caveats

### 8.1 Where the ELF bytes in the theorem come from (step D)

The track 3 and track 4 theorems are about a Lean constant (`Track4.Dense.denseElf`, a list of
bytes). Something must connect that constant to the file that was benchmarked.

- **Track 3, since step D.** `check_trust.lean --dump-elf` reads the bytes of `denseElf` and
  `sparseElf` from the kernel-checked term in the environment where the theorem is checked. It
  accepts only a small set of term shapes (list cons and nil of bytes, list append through the
  exact instance, `let`, byte literals below 256, and safe definitions of type `List UInt8`),
  checks that the theorem's statement mentions the constant, and fails if the theorem is missing.
  The script then compares the dump's hash with the receipt and the built ELF, and `cmp`s the
  bytes [T3T], [P:1943-1944]. In the final checks the dumps are 75184 bytes (dense, hash
  `fdc25843…`) and 91048 bytes (sparse, hash `49933eab…`) [P:1950]. `elf_from_lean.py`, which
  reassembles the bytes from the Lean source text by regular expressions, is now only an
  untrusted cross-check on track 3.
- **Track 4 still uses `elf_from_lean.py`.** Its check script reassembles the ELF from the proof
  sources with that script and compares hashes [T4T "Reproducing the check"]. The coordinating
  agent ruled that track 4 stays this way [P:1943]. So for track 4, a trusted Python script links
  the theorem's byte constant to the measured file. This gap was found during the track-3 work:
  the script had been in the trust path without being listed [P:1913].

### 8.2 Each final published build was also checked from scratch

Each build in the final results was checked once, fully from scratch. Decision 14 ruled for
this for track 2 check42 and for track 3's dense and sparse builds [decision 14]. Decision 17
extended it to track 1's G1 and to track 4, dense and sparse [decision 17]. Each run below
started from a fresh `git worktree add --detach` at the stated commit, with an empty
`git status --porcelain` and HEAD recorded, and with no `.lake` directory at all. Nothing was
copied or reflinked into it: no `.lake/build`, no `.lake/packages`, no CompCert build and no
Kraken build. The Lake artifact cache was off (`LAKE_ARTIFACT_CACHE` and `LAKE_CACHE_DIR` unset)
and `HYBRID_OLEAN_CACHE` was unset [FS2:1-7], [FS3d:1-8], [FS3s:1-8], [FG1:1-11], [FT4:1-8].
Lake cloned every package at its `lake-manifest.json` revision, and the packages were still at
those revisions after the run [FS2:364479-364483], [FS3d:151022-151025], [FS3s:169698-169701],
[FG1:138632-138636], [FT4:311498-311501]. No log has a `Fetched` line [FS2:364485],
[FS3d:151030], [FS3s:169706], [FG1:138647], [FT4:311506]. The wrapper scripts are `t2.sh`,
`t3.sh`, `g1.sh` and `t4.sh` in `~/final-scratch/bin/`. The G1 and track 4 wrappers run their
setup in a subshell in which `set -e` takes effect. In `t2.sh` and `t3.sh`, the setup block is the
left side of an `||` list, so bash ignores its `set -e`. Their setup steps all succeeded and
printed the expected hashes, so the runs are unaffected.

- **Track 2, `5573b7ac`** (opt/track2). It is docs-only over `a29d15e5`, the commit of the earlier
  uncached run: `git diff --stat a29d15e5 5573b7ac` touches only `experiments/hybrid/WRITEUP-NOTES.md`
  and `experiments/hybrid/sde/`. CompCert was cloned and built at `7b1f02b0` [FS2:8-9] (build log
  `~/final-scratch/logs/t2-compcert-build.log`), and its `Makefile.config`
  is identical to the development checkout's [FS2:10-11]. CompCert4Lean's OCaml bridge was built
  against that CompCert [FS2:27-30]. Then `experiments/hybrid/check.sh` ran, and it fetched Kraken
  itself. Results: the two executables matched the recorded outputs on 214 graphs
  [FS2:289646-289647]; all 52 fixtures matched [FS2:289648]; the trust check passed with 1019421
  constants and the axioms `propext`, `Quot.sound` and `Classical.choice` [FS2:364447]; the
  dense hybrid hashes to `6e2002d3507fe750a9b1001e8863e75f8554ebba7d7445e0fbb6a331c570ad52`
  [FS2:364449] and the sparse hybrid to
  `30e7068ec91b9aac7867574374f57ade4add261de26d8190f85b8713f587b302` [FS2:364455]; EXIT 0
  [FS2:364474]; no line mentions `sorryAx` [FS2:364484]. The per-theorem axiom lines and the
  closing summary are identical to the `a29d15e5` run's (`opt-track2/.lake/t2-final.log`
  l.362641-362667) apart from paths. The log has 3595 `Built` lines and 850 `Replayed` lines
  [FS2:364485]. Of the `Replayed` lines, 346 are for CompCert4Lean modules, 75 for HexGraphIso and
  429 for NautyVerified. Each one replays the warnings of a module with a `Built` line earlier in
  the same log, which a later `lake build` in the same run then reloads. No output came from
  outside the run. These counts were made with `grep` and `awk` over the log.
- **Track 3, `b7bdc131`** (opt/track3), dense and sparse in separate worktrees. It is docs-only
  over `ac3bec73`, the commit of the E5 checks: `git diff --stat ac3bec73 b7bdc131` touches only
  track 3's `LEAD-HANDOFF.md` and `TRUST.md`. Track 4's layout-reference ELFs were rebuilt by
  `track4/build.sh` from a fresh nauty 2.9.3 download and hash to track 4's ELFs
  (`99bb6608…`, `867f7cd0…`, appendix B) [FS3d:9-13], [FS3s:9-13]. Track 3's `build.sh` then
  rebuilt the ELFs [FS3d:14-16], [FS3s:14-16]. Kraken was set up by `check_trust.sh` itself: the pin
  `7e805ea8` plus track 4's five patches. Its source tree is identical to the git archive of the
  trusted tree `711d3a8` (`~/track3-scratch/l12/fc/kt`). The only difference is that archive's
  untracked SDE install, `tool/sde` [FS3d:151026-151028], [FS3s:169702-169704]. Kraken was built
  in the run: 160 jobs, with no `Replayed` line in that phase [FS3d:18-1716], [FS3s:18-1716].
  - Dense: 4032 jobs [FS3d:151000]; eight theorems with `propext`, `Classical.choice` and
    `Quot.sound`, and `Track4.Dense.dense_load` with `propext` and `Quot.sound`
    [FS3d:151001-151009]; 75184 ELF bytes from the kernel term [FS3d:151010]; 46885 constants
    [FS3d:151011]; `fdc25843934da9ccaed94a229dd3690e2758fe080da7dda4b72e440851a0755f` from the
    kernel term, the receipt, the proof sources and the built ELF [FS3d:151012-151015]; EXIT 0
    [FS3d:151017]. 2209 `Built` lines and one `Replayed` line [FS3d:151030]. The replayed line
    is `Kraken.SeparationMem` [FS3d:1729], which was built at [FS3d:21] in the same run.
  - Sparse: 4268 jobs [FS3s:169667]; 17 theorems with the standard three axioms, and
    `Track4.Sparse.sparse_load` with `propext` and `Quot.sound` [FS3s:169668-169685]; 91048 ELF
    bytes [FS3s:169686]; 48605 constants [FS3s:169687];
    `49933eab36c50d958133fbf8cfeafd848169443101283501fd2169f2d3bd748c` four times
    [FS3s:169688-169691]; EXIT 0 [FS3s:169693]. 2327 `Built` lines and one `Replayed` line
    [FS3s:169706], again `Kraken.SeparationMem` [FS3s:1729], built at [FS3s:26] in the same run. Both axiom blocks are
    line-for-line identical to E5's (`check_trust_e5d.log` and `check_trust_e5s.log`).

- **Track 1 G1, `38e4a8fd`** (opt/track1-g1). This is the commit appendix C gives for G1. It is
  docs-only over `c709b863`, the commit of the G1 guard run [T1 "Static freestanding link"]:
  `git diff --stat c709b863 38e4a8fd` touches only `experiments/optimization/TRACK1.md`.
  - Setup. CompCert was cloned and built at `7b1f02b0`, the same pin as track 2's, since both
    use CompCert4Lean `03d48470` [FG1:12-14]. Its build log is
    `~/final-scratch/logs/g1-compcert-build.log`, and its `Makefile.config` is identical to the
    development checkout's. Lake cloned the packages [FG1:15-30], and CompCert4Lean's bridge was
    built against that CompCert [FG1:31-34]. The pinned glibc `struct_FILE.h` of
    `experiments/optimization/GUARDS.md` was downloaded and its hash checked [FG1:35-36].
  - Corpus. `scripts/build_gcc.py --check` reads the benchmark corpus from the sibling path
    `../opt-bench/.lake/verified-opt`. The run therefore made a second fresh worktree beside the
    first, at opt/bench `a205e5cf`, again with an empty porcelain and no `.lake` [FG1:6-9]. In it,
    `corpus.py materialize` regenerated the 149 inputs. It used hex-dev's `graphiso_corpus.py`,
    fetched at `d04666d4`, the commit the manifest records, with its file hash checked; it also
    downloaded the bliss archives. Every input hash matched the manifest [FG1:37-40]. The
    expected outputs were then produced by the HexGraphIso entrants `nvDenseBench` and
    `nvSparseExpected`, built in the run. All 298 matched the hash and length that the committed
    manifest pins for them [FG1:138585-138586]. The helper is `~/final-scratch/bin/g1_expected.py`.
    Unlike `expected.py`, it does not rewrite the manifest.
  - Trust check (`scripts/check_trust.sh`). 2072 jobs [FG1:72446]. The six `*_source_*`
    theorems and the six `link_eq`/`clight_eq`/`locals_eq` equations are on `propext`,
    `Classical.choice` and `Quot.sound` [FG1:72448-72459]. 36436 constants [FG1:72460]; exit 0
    [FG1:72461].
  - Guard (`scripts/build_gcc.py OUT --check`). The frontend's Csyntax is identical to the
    committed JSON for all ten units [FG1:138591-138600]. Exactly the four `_Float` typedef lines
    were filtered [FG1:138601], and 662 `_Static_assert`s hold [FG1:138602]. `lint_order` finds
    nothing (dense: 79 functions, 4 reviewed; sparse: 99 functions) [FG1:138607-138608]. The
    dynamic ELFs reproduce guard-p2h, `ba7a2a2c…` and `be981fec…` [FG1:138609-138610]. The static
    G1 ELFs are `9be4336be1fe2d7e02a0cc4e1185faf577b1482f21b7f9305800315c15ca7de2` and
    `c4cc123ec22a1cde4000ed7b484e112297aa6e89f70330e486d33a7864f485a1`, each with an empty
    `nm -u` [FG1:138611], [FG1:138613]. Corpus 149/149 and fixtures 52/52 on all four ELFs
    [FG1:138616-138623]; EXIT 0 [FG1:138625]. The receipt records commit `38e4a8fd` and a clean
    tree [FG1:138637].
  - Counts. No line mentions `sorryAx` [FG1:138646]. 3158 `Built` lines and 195 `Replayed`
    lines [FG1:138647]. All 195 are in the `lake build nvDenseBench nvSparseExpected` step: 116
    for CompCert4Lean modules, 75 for HexGraphIso and 4 for NautyVerified. Each replays a module
    whose `Built` line is earlier in the same log, from the trust check's build
    (`~/final-scratch/bin/check_replayed.py`, output `~/final-scratch/logs/g1.replayed.txt`).
  - Expected values. The G1 guard log, `opt-track1-tly/.lake/g1/guard-g1.log`, is no longer on
    disk: that worktree has no `.lake`. The run was compared with what TRACK1.md and the plan
    record from it [T1 "Static freestanding link"], [P:1500-1505]: all four ELF hashes, the
    149/52 counts, the empty `nm -u`, and the 662 asserts all match. No constant count was
    recorded for the trust check at the p2h proofs, which G1 did not change. The last recorded
    count, 36214 for the G0-era optA check [T1], predates round 2's proofs.
- **Track 4, `f48b9d9d`** (opt/track4), dense and sparse in one run. It is docs-only over
  `b9f6e8e3`, the HEAD of the earlier clean-clone check: `git diff --stat b9f6e8e3 f48b9d9d`
  touches only track 4's `LEAD-HANDOFF.md`, `STATUS.md` and `TRUST.md`.
  - Setup. `track4/build.sh` built the ELFs from a fresh nauty 2.9.3 download:
    `99bb6608b065dc49b72ea6d215199816618294cf50202bc008aed8b3edca1408` and
    `867f7cd0d0fe08fe3f8322e8a93811d0bee94fec27d85ade2842ff2031e78875` [FT4:9-13]. Then
    `TRACK4_SPARSE_FINAL=1 check_trust.sh DENSE_ELF SPARSE_ELF` ran with both built ELFs
    [FT4:14]. It does the dense step and then the sparse-final step. The earlier check passed no
    ELF, so it did not compare built bytes. Kraken was set up by `check_trust.sh` itself: the pin
    `7e805ea8` plus track 4's five patches, built in the run in 160 jobs, with no `Replayed` line
    in that phase [FT4:15-1713]. Its source tree is `a86eaf59`, the same tree as in the track 3
    runs. It is identical to the git archive of the trusted `711d3a8` apart from that archive's
    untracked `tool/sde` [FT4:311502-311504].
  - Dense. 3360 jobs [FT4:111108]. Seven theorems with `propext`, `Classical.choice` and
    `Quot.sound`, and `Track4.Dense.dense_load` with `propext` and `Quot.sound`
    [FT4:111109-111116]. 31526 constants [FT4:111117]. The proof sources, the receipt and the
    built ELF all give `99bb6608…` [FT4:111118-111120], and the step passed [FT4:111121].
  - Sparse. 4238 jobs [FT4:311470]. 16 theorems with the standard three axioms, including
    `Track4.Final.sparse_elf_correct`, and `Track4.Sparse.sparse_load` with `propext` and
    `Quot.sound` [FT4:311471-311487]. 58751 constants [FT4:311488]. `867f7cd0…` from the proof
    sources, the receipt and the built ELF [FT4:311489-311491]; passed [FT4:311492]; EXIT 0
    [FT4:311493].
  - Comparison. Both axiom blocks, both constant counts and both job counts are line-for-line
    identical to the earlier clean-clone check's (`~/track4-scratch/cleancheck-sparse.log`
    l.109651-109660 and l.310012-310030). No line mentions `sorryAx` [FT4:311505].
  - Counts. 2557 `Built` lines and 219 `Replayed` lines [FT4:311506]. One `Replayed` line is in
    the dense build, `Kraken.SeparationMem` [FT4:1726], built at [FT4:18]. The other 218 are in
    the sparse build: 140 for Track4 modules, 75 for HexGraphIso, `Kraken.SeparationMem` again,
    and two NautyVerified spec modules. Each one replays a module whose `Built` line is earlier
    in the same log (`~/final-scratch/logs/t4.replayed.txt`).

The earlier final runs, which these supersede as the published evidence, inherited build outputs.
Track 2's `a29d15e5` run reflinked `.lake/build` and `.lake/packages` from the development tree.
Its 1191 `Replayed` lines loaded `.olean` files from that earlier build [T2N §4 "What the final run
rebuilt"]. Track 3's E5 checks reflinked the trusted Kraken checkout with its build
(`~/track3-scratch/l16/ct.sh`) [P:1950]. Track 4's clean-clone check
(`~/track4-scratch/cleancheck-sparse`, HEAD `b9f6e8e3`) was run 3 in a clone where runs 1 and 2
had been interrupted [P:1089-1100]. Its log, `~/track4-scratch/cleancheck-sparse.log`, has 812
`Built` and 533 `Replayed` lines, and its first line is a `Replayed` line (`Kraken.SeparationMem`).
So it reused build outputs made before that log began, most likely by the interrupted runs.
Track 1's G1 guard ran in the development worktree `opt-track1-tly`, and its
build provenance was not recorded.

Track 1's CompCert-compiled build, frozen at `track1-blk-backend` (section 4.4), was not re-checked.
Decisions 14 and 17 did not name it, and G1 is the primary track 1 entrant.

### 8.3 The shared Lake cache incident

The host exports a machine-wide Lake artifact cache (`LAKE_ARTIFACT_CACHE`, `LAKE_CACHE_DIR`).
Twice a clean check restored artifacts from it and then found an `.olean` missing: track 2
check41 run 1 lost `Kraken/Parser.olean`, and track 3's sparse iteration 9 check lost
`Dense/Basic.olean`. Both failed with a build error, never a false pass, but each cost a full
rerun [P:1892], [P:1897], [decision 13]. From then on every clean check ran with the cache
variables unset. A proof worker also replaced read-only cache hardlinks in a copied
`.lake/build` with private copies, which counts as writing into `.lake/build`; since then no
agent writes there [P:1934], [decision 13].

Decision 13 ruled that the shared cache is used for development builds and candidate checks.
Only the single final, write-up-grade run of each chosen build unsets it, and no agent writes into
`.lake/build` [decision 13]. Those final runs are the from-scratch runs of section 8.2, all with the
cache variables unset [FS2:6], [FS3d:7], [FS3s:7], [FG1:10], [FT4:7].

### 8.4 check40's speedup was measured only on Zen 4

Track 2's check40 zeroes memory in `refine_core` and `bestcell_core` with 256-bit VEX `vmovdqu
%ymm0` stores and no `vzeroupper`. This does not affect results: the upper register halves are
ordinary architectural state in Kraken and on hardware, and every later vector instruction is
VEX. It can affect speed: Zen 4 has no penalty for dirty upper state, but on Intel CPUs that
penalize non-VEX SSE after it, the C after these routines may run slower, with the same output.
check40's gain (1.0258 total / 1.0224 geomean on the re-gate) is Zen 4 evidence only [T2N §5],
[P:1867], [P:1892].

More generally, every speed number here comes from one host, an AMD EPYC 9R14 [T2N §5].

### 8.5 Instruction-coverage gaps in the differential tests

Kraken's instruction semantics are trusted, so new instruction encodings were checked by
*differential tests*: the same instructions run natively and under Intel's Software Development
Emulator (SDE), compared with Kraken's model. Gaps found along the way:
- The pinned Kraken test suite has no `inc` test at all, so earlier `incq`/`incl` uses in
  `refine_cells` were uncovered until track 2 added exact-form tests [P:1808].
- Track 2's check35 used 32-bit `cmovcc` and `subl r32,r32` without a direct SDE test; they were
  accepted on Kraken's semantics after review and tested later [P:1784], [P:1808].
- Track 3's iteration 13 added three operand forms with no exact test at the pin; they were
  accepted on clause identity with tested forms and exact-form tests run first on a newer Kraken
  (`3ed6ee76`) and then on the trusted tree [P:1800], [T3T row 13].
- Track 3's sparse iteration 9 had 9 new operand forms, not the 2 first reported, because the
  coverage diff was taken against the wrong base. The newer Kraken used for earlier SDE runs
  lacks `pcmpeqd`, `por` and legacy `movq` entirely (they come from track 4's patch 0005), so all
  9 were re-tested on a runner built from the trusted tree, 10/10 passing. One residual,
  `cmpq mem[abs],r64x`, has only nearest-form coverage [P:1848], [P:1850], [T3T row 9].
- Track 2 re-ran its tests on its own trusted tree (the unpatched pin): 11/11 at check37
  [P:1854], and its 17-test upstream package passes 17/17 on both the pin and upstream [P:1933].
- Not yet done: a cumulative operand-form census of the final ELFs [P:1848].

### 8.6 An ordered pointer compare in `t3_tcR`, proved safe

After bugs 2 and 3, ordered pointer compares were banned in new code. One predates the rule:
`t3_tcR`'s `.Ltr_Wvout`/`.Ltr_Wvin` loops use `cmpq %r14,%rsi; jb` on pointers (added at dense
iteration 11). It is proved safe from the bound `Fx.bS` (`pS + 8M ≤ 2^47`), which rules out
wrap-around [P:1919], [T3H §b].

### 8.7 A process gap: the it15 merge was checked dense-only

Track 3's iteration 15 was merged at `f06305cc` after a dense trust check only. At that commit the
sparse theorem did not build: a sparse proof file opens both the dense and sparse namespaces, and
iteration 15's new dense names made seven uses ambiguous. The sparse ELF and its behaviour were
unaffected; only the proof failed to elaborate. The fix (`t3/sfix` `b918a176`, seven name
qualifications) was folded into iteration 16, whose sparse check is the evidence. Rule since
then: every track-3 merge needs a passing check for both variants, unless the dense/sparse split
shows the other closure is untouched [T3T "Process gap"], [P:1935].

### 8.8 `bv_decide` lemmas

`bv_decide` is a Lean tactic for bit-vector goals that can rely on the axiom `Lean.ofReduceBool`,
which trusts Lean's compiler. Some proof files inherited from track 4 use it: `Fn/Memcpy.lean`,
`Fn/Shortprune.lean`, `Sp/Fn/Memcpy.lean`, `Sp/Fn/Shortprune.lean` and
`Sp/Fn/Sortindirect/PartRunL.lean`. These modules are in the import closure of the final theorems:
both final checks build them (e.g. `check_trust_e5d.log` "Built Track4.Fn.Shortprune"). They add
no axiom. Track 4's `check_trust.lean` requires every constant declared in any imported `Track4`
module to depend only on `propext`, `Classical.choice` and `Quot.sound`, and both final checks pass
that test. A direct spot check agrees: `#print axioms Track4.Fn.Prune.low128`, a lemma proved by
`bv_decide` (`Fn/Shortprune.lean:126-131`), reports `[propext, Classical.choice, Quot.sound]`.
Earlier notes calling these lemmas "outside the closure" were imprecise. The accurate claim is that
they are inside the closure and use no extra axiom.

### 8.9 Other recorded items

- **Track 2 orphan files.** 25 proof files are not imported by anything; 21 became dead during the
  experiment as C proofs were replaced by assembly routines, and one no longer compiles. They are
  allowlisted, nothing was deleted, and whether to prune them is the owner's call [P:1853]. A
  matching orphan scan for track 3 was requested for the write-up [P:1851] and is not recorded as
  done.
- **Track 2's I/O and the model.** Input bytes exist only as volatile-load events in the C-level
  I/O model, so an assembly routine cannot read the input buffer; every I/O speedup in track 2 is
  verified C [T2N §4], [P:1835].
- **Dense theorem bound.** Track 1's `refine` gained an internal precondition `n < 2^30 - 1`; no
  statement changed [P:720].

## 9. Wrapped up: plateau evidence

The experiment is wrapped up. Both of the fastest tracks stopped because nothing left passed the
1.02× gate, and decision 15 ruled against another round [decision 15].

**Track 2 (DP6, `opt-track2/.lake/t2-cl/DP6/REPORT.txt`)** [DP6], [T2N §6]:
- Premise: check42 dense against track 3 iteration 15, cycles 0.9604 total / 0.9841 geomean
  (track 3 ran 4.1% more cycles). Where track 3 was cheaper, its wins added up to 266 Mcycles,
  2.5% of track 2's total.
- Screens: an `isautom` phase-2 refinement gave 1.0040 / 1.0061; removing the pair path gave
  0.9995; track 3's cell-end layout is bounded by the profile at 0.4–1.2% and would be a contract
  change across 57 Lean files, so it was not built.
- Remaining levers, each below the gate and each a contract or C change: `refine_core`'s per-call
  zeroing (1.1%), the C I/O (about 1.3%), and a port of track 3's out-step run (at most 1.4%).
- Sparse was parked earlier: the best four-routine package gave 1.011–1.019 [T2N §6], and a later
  fold bundle 1.011–1.016 / 1.014–1.018 [P:1847].

**Track 3 (the iteration-17 search, `~/track3-scratch/l12/d17/REPORT.txt`)** [D17]:
- Premise: iteration 16 against check42, cycles 1.0065 total / 1.0318 geomean, roughly level.
- RS, a store-free rewrite of the out-step run (23.5% of cycles), was 0.904 / 0.923: the existing
  routine is at its instruction floor (about 7 instructions per element for the test, 9.5 with
  the move, matching the old code).
- RS2 gave 0.968 / 0.972; TP2 gave 1.0067 / 1.0020 (below the gate, parked); RS + TP2 gave
  0.912 / 0.923.
- Remaining ideas are at most about 1% each and need a contract change.
- Sparse: the s10 attempts gave 1.0147 / 1.0065 and 1.0116 / 1.0044 in cycles, below the gate,
  and are parked [P:1891], [T3H "Standing warnings"].

**Track 1** paused earlier: after G1, no candidate above 1.02× remained, and its sparse I/O (16%
of cycles) is bound by the volatile I/O model [P:1439-1445], [P:1512-1513].

Decision 15 ruled to wrap up: no further optimization round, neither a contract-changing dense
round nor a sparse-focused research round. All tracks moved to the write-up and cleanup, including
the from-scratch final checks of section 8.2 [decision 15].

## 10. Future work

- **A verified optimizing compiler.** Out of scope for this experiment by the owner's ruling: "a
  verified optimized compiler comes later, but not today", and the write-up is to say explicitly
  that a verified optimizing compiler is out of scope for now [P:1190], [P:1202]. Track 1's CompCert
  build shows what the current verified compiler gives: the remaining gap to gcc on the same
  sources was attributed to code generation (no loop-invariant code motion, invariant spills,
  sign extensions) [P:893]. A depth-weighted register-allocation heuristic was tried and gave
  nothing [P:610-613].
- **A buffer-based I/O model.** Decision 11 kept the published volatile I/O model unchanged
  [decision 11]. In a buffer model, each filled input chunk would be ordinary readable memory
  after `nv_sysread`. That would let assembly do I/O work in track 2 and wide loads in track 1;
  on track 2's final profile I/O is the largest remaining gap to track 3, about 1.3% of cycles.
  Kraken support for a high-half multiply would also let output produce two digits per division
  [T2N §4].
- **Smaller items** recorded during the run: step D for track 4; the cumulative operand-form census; an orphan-file decision
  for both tracks; and measuring check40 on an Intel CPU (sections 8.1–8.9).

## 11. Owner decisions

Resolved:
- Decision 12: the 17 SDE-checked Kraken instruction tests (`experiments/hybrid/sde/upstream/` on
  opt/track2) are not sent upstream. All 17 already pass on Kraken upstream, and each form shares its
  semantic clause with forms Kraken already tests. So they add little for Kraken, while costing a
  review of about 1,300 lines. They stay here as evidence for this project's trust argument.
- Decision 13: the shared Lake cache is used for development builds. Only the final runs unset it
  (section 8.3).
- Decision 14: one from-scratch proof check per final published build. Done for track 2 and for
  track 3 dense and sparse, all passing (section 8.2).
- Decision 17: the same for track 1 G1 and track 4. Both done and passing (section 8.2).
- Decision 15: wrap up. No further optimization (section 9).

## Appendix A. Citation keys

| Key | Source |
|---|---|
| [P:n] | `/local/home/kmorrsn/nauty-verified/VERIFIED-OPTIMIZATION-PLAN.md`, line n, as of the 1953-line version of 2026-12-16 (untracked, read-only) |
| [B0], [B52], [B53], [B:section] | `experiments/verified-opt/README.md` on opt/bench `5b626054`: frame 0, Frame 52, Frame 53, or the named section |
| [T1 "section"] | `experiments/optimization/TRACK1.md` on opt/track1 `b905ec91` |
| [T2N §k] | `experiments/hybrid/WRITEUP-NOTES.md` at `5573b7ac` (opt/track2) |
| [T2T] | `experiments/hybrid/TRUST.md` at `5573b7ac` |
| [T3T], [T3T row k] | `experiments/verified-opt/track3/TRUST.md` at `d3efe068` (opt/track3) |
| [T3H], [T3H §x] | `experiments/verified-opt/track3/LEAD-HANDOFF.md` at `d3efe068`, section `000…x` |
| [T4T] | `experiments/verified-opt/track4/TRUST.md` on opt/track4 `f48b9d9d` |
| [DP6] | `opt-track2/.lake/t2-cl/DP6/REPORT.txt` |
| [D17] | `~/track3-scratch/l12/d17/REPORT.txt` |
| [decision N] | `.decisions/N-*.md` (open) or `.decisions/resolved/N-*.md` in the main worktree |
| [FS2:n] | `~/final-scratch/logs/t2.log`, line n: track 2's from-scratch run at `5573b7ac` |
| [FS3d:n], [FS3s:n] | `~/final-scratch/logs/t3-dense.log` and `t3-sparse.log`, line n: track 3's from-scratch runs at `b7bdc131` |
| [FG1:n] | `~/final-scratch/logs/g1.log`, line n: track 1 G1's from-scratch run at `38e4a8fd` |
| [FT4:n] | `~/final-scratch/logs/t4.log`, line n: track 4's from-scratch run at `f48b9d9d` |
| [docs/trust.md] | `docs/trust.md` on main |

## Appendix B. Artifacts and logs

| Build | ELF sha256 | Theorem | Check log |
|---|---|---|---|
| track 4 dense | `99bb6608b065dc49b72ea6d215199816618294cf50202bc008aed8b3edca1408` | `Track4.Final.dense_elf_correct` | `~/final-scratch/logs/t4.log` (from scratch, [FT4:111121]), `~/track4-scratch/lead/clean.log` [P:518-519] |
| track 4 sparse | `867f7cd0d0fe08fe3f8322e8a93811d0bee94fec27d85ade2842ff2031e78875` | `Track4.Final.sparse_elf_correct` | `~/final-scratch/logs/t4.log` (from scratch, [FT4:311493]), clean clone `~/track4-scratch/cleancheck-sparse` [P:1090] |
| track 3 dense it16 | `fdc25843934da9ccaed94a229dd3690e2758fe080da7dda4b72e440851a0755f` | `Track3.dense_elf_correct` | `~/final-scratch/logs/t3-dense.log` (from scratch, [FS3d:151017]), `~/track3-scratch/logs/check_trust_e5d.log` (E5), `check_trust_d16.log` (frame 53) |
| track 3 sparse it9 | `49933eab36c50d958133fbf8cfeafd848169443101283501fd2169f2d3bd748c` | `Track3.sparse_elf_correct` | `~/final-scratch/logs/t3-sparse.log` (from scratch, [FS3s:169693]), `~/track3-scratch/logs/check_trust_e5s.log` (E5), `check_trust_s9.log` (frame 52) |
| track 2 check42 dense | `6e2002d3507fe750a9b1001e8863e75f8554ebba7d7445e0fbb6a331c570ad52` | `NautyVerified.Hybrid.densenauty_track2` | `~/final-scratch/logs/t2.log` (from scratch, [FS2:364474]), `opt-track2/.lake/t2-final.log` (uncached, reflinked), `.lake/t2-check42.log` |
| track 2 check36 sparse | `30e7068ec91b9aac7867574374f57ade4add261de26d8190f85b8713f587b302` [P:1810], [FS2:364455] | `NautyVerified.Hybrid.Sparse.sparsenauty_track2` | as above |
| track 1 G1 dense (gcc) | `9be4336be1fe2d7e02a0cc4e1185faf577b1482f21b7f9305800315c15ca7de2` | `densenauty_source_correct` | `~/final-scratch/logs/g1.log` (from scratch, trust check [FG1:72461], guard [FG1:138625]), `opt-track1-tly/.lake/g1/guard-g1.log` (no longer on disk) [P:1500] |
| track 1 G1 sparse (gcc) | `c4cc123ec22a1cde4000ed7b484e112297aa6e89f70330e486d33a7864f485a1` | `sparsenauty_source_correct` | as above |
| track 1 blk dense (CompCert) | `8881f6672acd6cbe56971f5be64704fcd82bccaae605ead47baa4ca38c62b140` | binary theorems at `track1-blk-backend` | `.lake/blk/check-trust-blk.log` [T1] |
| track 1 blk sparse (CompCert) | `2d20e1993e8c39bcae9a943e9de8f71c52f92e8e2aa2c634dfc7c73a80f94770` | as above | as above |

Benchmark runs: `runs/frame53-dense`, `runs/frame52-sparse` (under `experiments/verified-opt/`),
with provenance in `entrants-frame53.json` and `entrants-frame52.json` [B52], [B53].

## Appendix C. Commits

| Branch | Commit | What |
|---|---|---|
| opt/bench | `f1741b93` | frame 52 |
| opt/bench | `5b626054` | frame 53 |
| opt/track1 | `b905ec91` | handoff after G1; G1 itself at `38e4a8fd` (opt/track1-g1), docs-only over the guard run's `c709b863`; from-scratch run (section 8.2) |
| opt/track1 | `5a02aae0` | local tag `track1-blk-backend`, the frozen CompCert backend chain |
| opt/track2 | `5573b7ac` | final state (docs); from-scratch run (section 8.2) |
| opt/track2 | `a29d15e5` | final uncached run |
| opt/track2 | `e824a4dc` | check42 merged; clean check at `a183b8a1` |
| opt/track3 | `b7bdc131` | final state (docs); from-scratch runs (section 8.2) |
| opt/track3 | `d3efe068` | handoff state cited as [T3T], [T3H] |
| opt/track3 | `ac3bec73` | merge of the dense/sparse decoupling and step D (final E5 checks) |
| opt/track3 | `02760bc6` | dense iteration 16 merged |
| opt/track3 | `70260596` | sparse iteration 9 merged |
| opt/track3 | `f06305cc` | dense iteration 15 merged (the dense-only check, section 8.7) |
| opt/track4 | `f48b9d9d` | sparse done, docs-only over the clean-check commit `b9f6e8e3`; from-scratch run (section 8.2); dense theorem at `4f33b9a`, dense trust story `95c5d55`/`36bacd9` |

## Appendix D. Scope

The text was written from the sources in appendix A. Writing it ran no build, benchmark or Lean
job. The exception is the from-scratch checks of section 8.2, which were run once each for this
write-up. Their logs are under `~/final-scratch/logs/` and their wrapper scripts under
`~/final-scratch/bin/`. Line counts quoted from logs in sections 8.2 and 8.8 were counted with
`grep`. For the G1 and track 4 runs, `~/final-scratch/bin/check_replayed.py` also matched each
`Replayed` line to an earlier `Built` line. The expected values for those two runs were written to
`~/final-scratch/expected/` before they started.

## Appendix E. Discrepancies found between sources

- **Track 1 G1 guard log.** Appendix B and the plan cite `opt-track1-tly/.lake/g1/guard-g1.log`,
  but that worktree no longer has a `.lake`, so the log and the p2h trust-check logs it sat beside
  are gone. The from-scratch run (section 8.2) was compared with the values TRACK1.md and the plan
  record from it, and is now the published record.
- **Track 3 reflink.** The decision-14 note first said track 3's checks reflink "in the same way" as
  track 2's. They do not: only the trusted Kraken checkout's build is copied, and the project is
  compiled in the run (section 8.2). The decision file has been corrected.
- **Track 3 TRUST.md change log.** Its diff-A entry described the check before step D. A note was
  added on opt/track3 (b7bdc131). The comment next to `HDR` in `gen_dense.py`, a trusted file, still
  reads the old way. It is only a comment and is left unchanged.
- **Track 1 and decision 10.** TRACK1.md's G0 trust list calls the order lint
  (`scripts/lint_order.py`) "the evidence" for evaluation order. That text predates decision 10,
  whose ruling (no lint; the Clight theorem only, with gcc `-Wall` cleanliness as informal evidence)
  is authoritative. TRACK1.md's G1 wording, which covers the published track 1 build, follows the ruling.
  The G0 text is a historical record and is left unchanged.
- **`bv_decide` files.** Earlier notes said the `bv_decide` lemmas were "outside the closure". They
  are imported, and use no extra axiom (resolved in section 8.8, with a direct `#print axioms` check).
- **Proof-caught bug numbering.** The numbered list (#1–#4) starts at track 2's check31, but the
  plan records an earlier proof-stage catch, track 3's CT3 design (section 7, "Earlier and
  related cases").
- **Iteration 16 merge parent.** The README's frame 53 section calls opt/track3 `02760bc6` "the
  merge of t3/i16 1dcb4371"; the plan records it as a merge of `t3/i16` `b67b09a7`, a docs-only
  commit on top of `1dcb4371` [P:1940]. The checked tree is the same.
