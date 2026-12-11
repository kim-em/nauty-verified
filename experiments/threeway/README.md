# Dense nauty, nauty with assembly, and HexGraphIso

[Subsequent C and assembly experiments and animated cactus plot](../optimization/README.md)

This benchmark times a complete dense canonical search on identical coloured graphs. The C entrants use nauty 2.9.3. The candidate substitutes the pilot’s 73-byte SysV AMD64 `nextelement`. HexGraphIso runs the pinned native-compiled Lean search. The measured C configuration uses the repository’s 64-bit portable setword flags and zero-filling allocator. Comparisons with a distribution’s CPU-tuned nauty build would need a separate baseline.

All three entrants completed all 214 instances and agreed byte for byte. Across the 150 local instances, the geometric-mean speedup over portable C was **1.0234×**, replicated at **1.0236×** on a second core. Across the 64 published instances it was **1.0265×**. The longer published searches saw less benefit. Summing their per-graph median times gives a speedup of **1.0047×**.

[Cactus plots, paired speedups and numerical results](figures/README.md) · [Local samples](results/samples.csv) · [Published samples](published/samples.csv)

## Proof status

**The optimized executable has a checked fragment proof. Whole-program refinement is open.** The proof runner hashes the actual timed ELF, extracts both linked symbols, reconstructs their instruction addresses, and runs the Kraken proofs and axiom audit. For valid inputs, the leaf returns the next member or the sentinel. From entry through return, dense undirected `isautom` returns exactly the Boolean computed by HexGraphIso and restores the specified caller state. The audit covers the normal and empty-graph theorems. The ELF decoder, extraction and x86 model are part of the trust boundary. [Proof receipt](proof.json) · [Theorems](../kraken/Bridge.lean) · [Extraction](../kraken/extract.py)

The repository’s whole-program theorem requires `Compiled tp`, an equation identifying its assembly program as the output of CompCert4Lean on the linked dense sources. The timed candidate contains Clang-compiled C, a hand-linked leaf and a timing wrapper. Its other direct callers of `nextelement` include `refine`, `refine1`, `firstpathnode0`, `othernode0` and `pruneset`. A general leaf contract supplies the callee’s guarantee once its preconditions hold. The proof for `isautom` discharges them for that caller. [Whole-program theorem](../../NautyVerified/Statement/Final.lean) · [Compilation premise](../../NautyVerified/Statement/Dense.lean) · [Call contract](../kraken/Caller.lean)

The separate CompCert4Lean experiment proves whole-search behaviour with CompCert Asm callers and a Kraken external provider, and checks every direct native call site in its own linked ELF. [CompCert4Lean hybrid proof](../hybrid/README.md)

Disassembly shows 13 direct calls to the replacement across those six functions in the measured image.

The production milestone is a theorem about the **mixed linked search program** on every valid input, from which termination and equality of the entire output trace follow. A hybrid route would emit the bulk C with CompCert4Lean, identify the linked replacement symbol, and prove that the Kraken call realizes the corresponding CompCert call, including memory blocks, stack separation, registers and observable effects. Simply editing the emitted assembly also loses the compilation equation. At this pin, the CompCert x86 interpreter even groups `Pbsrq` with instructions whose direct execution is `Stuck`; the project’s normal assembly expansion is an explicit trust boundary. The benchmark checks equivalence on its corpus and the receipt records exactly the fragment the kernel checked. [Harness environment](../../NautyVerified/Statement/Harness.lean) · [Pinned CompCert x86 semantics](https://github.com/kim-em/compcert4lean/blob/03d48470d58705ccfe876e3dc86e8fbda159df88/CompCert4Lean/X86/Asm.lean#L912)

## Inputs and timing

- **Local corpus.** All 52 repository fixtures and the full 98-instance canonical-search sweep from hex-dev. It covers two circulant families, grids, hypercubes, Kneser, Johnson, Paley, cyclic Latin-square and seeded random graphs. The generator calls the pinned Lean family definitions, including their vertex numbering and RNG. [Local fixtures](../../tests/fixtures) · [Upstream instance list](https://github.com/kim-em/hex-dev/blob/e98ff024b0e0bbcdc940c3edd869ec88ba053422/bench/HexGraphIso/Cactus.lean)
- **Published corpus.** Every graph through 512 vertices in the affine-geometry, Cai–Fürer–Immerman, Miyazaki and triangular archives from the bliss benchmark collection. The rule selects 9, 16, 12 and 27 files respectively. Input hashes identify their original labelings. These are 64 instances from four families in a larger collection. [Archive pins and importer](bliss.py) · [Published graphs](https://users.aalto.fi/~tjunttil/bliss/benchmarks.html)
- **Timed work.** Inputs and colour partitions are prepared before timing. The C driver restores the initial mutable partition, calls `densenauty` with canonical output enabled and captures each generator. The Lean driver calls `runState` once per repetition, then `finish`, retaining canonical output, emitted generators and orbits. This is HexGraphIso’s dense search, distinct from any extra work performed by its higher-level certificate or tactic APIs. Parsing, process startup and text serialization are outside all three timers. Both implementations incur their own allocation and data-structure costs. [C driver](timer.c) · [Lean driver](DenseBench.lean)
- **Correctness checks.** Every measured batch returns its last complete result. The runner compares the emitted generators in order, canonical labelling, orbits, all canonical graph words and all eight statistics, byte for byte. Fixture runs additionally check the recorded golden files. A mismatch or crash stops the run. An invocation exceeding the 20-second process deadline, which includes warmup, is recorded explicitly. The cactus includes entrants that finished every round for that instance. [Runner](run.py)
- **Sampling.** Each observation starts a process pinned to one logical CPU, warms the search once, then times a batch. Two calibration measurements choose a repetition count targeting 6 ms, capped at 65,536 searches. Slow graphs use one search per observation. Each graph has 12 rounds with the six entrant orders equally represented. Times are monotonic nanoseconds divided by the number of repetitions. The plotted time is the median of those 12 samples. The per-instance ratio preserves the pairing lost when cactus curves are sorted independently.
- **Repeatability.** The local replication changes CPU and ordering seed. The A/A control runs the same baseline executable in both native slots. The timings come from a shared AMD EPYC 9R14 host. The report gives both equal-graph geometric means and the ratio of sums of median times. Its bootstrap intervals resample paired rounds within each fixed graph and describe repetition noise on this machine. The C builds use identical objects for the surrounding search and identical addresses for `densenauty`, `isautom`, `refine` and `refine1`. The original and replacement leaf have different entry addresses. [Build](build.sh) · [Full samples](results/samples.csv)

The published sweep resumed after 48 fully recorded graphs. Both segments used the same binaries, CPU, seed and schedule. We checked every graph hash and round order when combining them. The timing metadata identifies both segments. [Published run](published/run.json)

## Where the local speedup comes from

On 15 local graphs the search never called the replacement. Their geometric-mean baseline/candidate time ratios were 0.9998× and 1.0011× on the two CPUs. On the 35 local graphs with at least 1,000 replacement calls, the ratios were 1.0663× and 1.0635×. Call counts come from a separate instrumented run whose full output was checked against the timed run. [Per-graph call counts](calls.csv) · [Counter](count.py)

## Reproduce

Run in a separate checkout with the repository’s Lean toolchain, Clang, GNU binutils, LLVM objdump, Python, and a Linux x86-64 host. The scripts use the repository’s usual Lake build cache. Replace the example CPU IDs with two CPUs in your process affinity mask. Output directories must be new.

```sh
bench=experiments/threeway
out=.lake/measurement
mkdir -p "$out"
"$bench/build.sh"
python3 "$bench/run.py" "$out/local" --cpu 71
python3 "$bench/run.py" "$out/replication" --cpu 42 --seed 91031
python3 "$bench/run.py" "$out/control" --cpu 42 --seed 27629 --aa
python3 "$bench/run.py" "$out/published" --cpu 71 --suite bliss
python3 "$bench/verify.py" "$out/proof.json" --run "$out/local/run.json" \
    --run "$out/replication/run.json" --run "$out/published/run.json"
python3 "$bench/count.py" "$out/calls.csv" "$out/local/cases.csv" "$out/published/cases.csv"
python3 -m venv "$out/plot-env"
"$out/plot-env/bin/pip" install matplotlib==3.10.8
"$out/plot-env/bin/python" "$bench/plots.py" --local "$out/local" --published "$out/published" \
    --replication "$out/replication" --control "$out/control" --proof "$out/proof.json" --out "$out/figures"
```

The proof check fetches the pinned Kraken revision or accepts its clean checkout via `KRAKEN_CHECKOUT`. The optional call counter links a separate diagnostic executable and checks its output against the measured output digest for each graph. It measures calls to the externally replaced symbol. Same-translation-unit calls left in C keep their original behaviour.

The design follows lean-zip’s use of a fixed corpus, a reproducible dashboard, and an explicit theorem as the boundary for optimizing. Here the whole-program proof milestone above remains outstanding. [lean-zip README](https://github.com/kim-em/lean-zip/blob/2f7a63f38195bc667a926881b55d10c9f8a88eeb/README.md#verification-enables-performance)
