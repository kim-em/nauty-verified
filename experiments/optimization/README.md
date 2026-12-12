# Optimizing dense nauty under a refinement contract

The timings below are the initial exploratory series. Subsequent optimization uses a separate [whole-program proof guard and stock baseline](GUARDS.md).

[Animated cactus plot](figures/progress.gif) · [Final frame](figures/latest.png) · [Per-frame numbers](figures/summary.json) · [Replication and compiler controls](figures/controls.json)

The six frames follow a set scan in assembly, a C population count, the combination, and two versions of a handwritten automorphism test. HexGraphIso is the dashed reference on every frame. The historical standalone measurements cover the discrete-start specialization. A subsequent [general-input assembly executable](standalone/README.md) now implements recursive search. Kraken supplies Lean semantics for instructions and a way to reason about decoded code. CompCert4Lean supplies the C semantics and verified compiler. The two can meet at a function call. [Kraken at the tested revision](https://github.com/AeneasVerif/kraken/tree/7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21) · [Existing mixed search proof](../hybrid/README.md) · [lean-zip’s verification and performance workflow](https://github.com/kim-em/lean-zip/blob/2f7a63f38195bc667a926881b55d10c9f8a88eeb/README.md#verification-enables-performance)

## Whole-search timings

Each cell is a speedup against portable nauty on the same inputs in the same run. **Mean** gives each graph equal weight and takes the geometric mean of paired ratios. **Total** divides the sum of baseline median times by the sum of candidate median times, so long searches count more. Higher is faster.

| Build | Local mean | Local total | Published mean | Published total |
|---|---:|---:|---:|---:|
| Portable nauty, Clang -O2 | 1.000× | 1.000× | 1.000× | 1.000× |
| Assembly set scan | 1.010× | 1.107× | 1.022× | 0.996× |
| C population count | 1.023× | 1.038× | 1.051× | 1.047× |
| C population count + assembly set scan | 1.045× | 1.174× | 1.082× | 1.053× |
| Above + handwritten automorphism test | 1.104× | 1.344× | 1.090× | 0.946× |
| Same test using Kraken-supported instructions | 1.107× | 1.329× | 1.082× | 0.915× |
| Unmodified C, Clang -O3 -march=native | 1.277× | 1.355× | 1.106× | 0.970× |

Portable nauty itself was 24.47× faster than HexGraphIso by paired geometric mean on the 150 local graphs and 16.93× faster on the 64 published bliss graphs. A repeat on a second core gave published total speedups of 1.057× for the C count plus assembly scan and 0.957× after adding the first handwritten automorphism test. The largest absolute time increases for that test in the first run were on cfi-48 (+14.9 ms), cfi-46 (+13.1 ms) and mz-24 (+9.7 ms). These are candidates for profiling before attempting another loop rewrite. [First published samples](bliss/samples.csv) · [Independent published samples](repeat-bliss/samples.csv)

All entrants completed all their assigned graphs. The experiment used a shared AMD EPYC 9R14, Clang 15, pinned CPUs, six interleaved position-balanced rounds per graph and calibrated batches targeting 3 ms. The portable builds share the dense search configuration. The host-tuned control enables native instructions and nauty’s normal CPU-dependent code selection with the same harness, zero-filling allocator and timer. Each process warms up, times prepared searches, then serializes the last complete result. Each returned output must match its archived digest, including generator order, canonical labels, orbits, graph words and eight statistics. The runner records every sample, ELF hash, input digest, CPU, seed and toolchain. The run metadata names the checkout’s parent commit at measurement time. The ELF hashes identify the experimental builds. Cactus curves sort each entrant independently. The displayed ratios preserve graph pairing. [Runner](measure.py) · [Corpus selection and timer details](../threeway/README.md) · [Build recipe](build.sh)

## What the proofs cover

- **Unmodified C.** The repository proves successful compilation of its pinned program and exact HexGraphIso output for every consistent behaviour on valid dense harness inputs in the stated bounds. The theorem targets CompCert’s x86 Asm semantics. The table measures separate Clang executables. [Final theorem](../../NautyVerified/Statement/Final.lean)
- **Changed C.** Lean proves the SWAR expression equals HexGraphIso’s population count for every 64-bit input, with the project’s axiom audit. The whole-program guard imports and links the candidate’s seven actual Csyntax units and requires a theorem about that exact program’s compiler result and all output. The stock proof passes on the regenerated stock units with the matching headers. It fails when applied to the new units. The subsequent proofs cover the regenerated Clight helper, both counting loops and the unchanged linked definitions. Connecting the changed refinement routines to the whole-program proof is open. [Arithmetic proof](Popcount.lean) · [Guard proposition](Candidate.lean) · [Guard runner](c_guard.py) Built by CompCert4Lean at O0, the SWAR candidate is slower than stock (0.83× total over the 214 graphs, 0.80× on bliss), because the helper becomes an out-of-line call. Track 1 drops it in favour of the proved word-window refinement. [Track 1](TRACK1.md)
- **Assembly in the C search.** The earlier set scan has a universal Kraken proof. The subsequent whole-search theorems cover Clight and CompCert Asm callers with a Kraken external provider. Thirteen native call sites have local proofs under caller-state hypotheses. Composition across reachable native states remains open. The first new automorphism test uses BSF and BT, outside the parser at this pin. The second uses BSR on an isolated low bit and shifts for membership. We decoded the latter from the timed ELF and checked 435 executions in Kraken against the graph predicate, including saved registers, return and caller memory. Native checks compare each variant against 2,064 automorphism decisions, including directed loops and multiword rows. Both new routines still need a universal proof and whole-search composition. [Assembly](isautom.S) · [Kraken checks](ReplayKernel.lean) · [Timed ELF receipt](kraken.json) · [Earlier mixed theorem and native obligations](../hybrid/README.md)
- **Standalone assembly.** An independently written densenauty handles a discrete starting partition, where every vertex has its own colour and the search visits only the root. It computes the canonical graph under the supplied labelling, singleton orbits and the harness-visible search statistics. It links with the common C input/output harness and zero nauty search objects. Non-discrete inputs exit with status 77. On 72 separate cases from 1 to 129 vertices it matched both references byte for byte. Across these cases it was **2.277× faster than portable nauty** by paired geometric mean (2.619× by total time, faster on 62/72). This measures a deliberately specialized fast path. The Kraken-compatible build now has a linked entry-to-return proof of the complete discrete search result under its calling convention. The whole executable proof and general refinement, individualization, backtracking and ordered generator emission remain open. [Standalone search](discrete.S) · [Case generator](check_rewrite.py) · [Standalone timings](discrete-cases/samples.csv)

## Reproduce and add a frame

Use the repository toolchain, Clang, GNU binutils, LLVM objdump, Python and Linux x86-64. The three-way build supplies the ordinary nauty and HexGraphIso drivers. Choose available CPU IDs and a fresh output directory. Keeping the first two suites on their respective cores allows direct comparison of frames across runs.

```sh
exp=experiments/optimization
out=.lake/optimization-reproduction
mkdir -p "$out"/{runs,threeway}
"$exp/build.sh"
python3 "$exp/check_rewrite.py"
"$exp/check_word.sh"
python3 "$exp/measure.py" "$out/runs/local" --cpu 71
python3 "$exp/measure.py" "$out/runs/bliss" --cpu 42 --suite bliss
python3 "$exp/measure.py" --replicate "$out/runs/repeat-local" --cpu 42 --seed 91413
python3 "$exp/measure.py" --replicate "$out/runs/repeat-bliss" --cpu 71 --suite bliss --seed 91413
python3 "$exp/measure.py" --tuned "$out/runs/tuned-local" --cpu 71 --seed 20981
python3 "$exp/measure.py" --tuned "$out/runs/tuned-bliss" --cpu 42 --suite bliss --seed 20981
python3 "$exp/measure.py" --kraken "$out/runs/kraken-local" --cpu 71 --seed 8253
python3 "$exp/measure.py" --kraken "$out/runs/kraken-bliss" --cpu 42 --suite bliss --seed 8253
python3 "$exp/measure.py" --discrete "$out/runs/discrete-cases" --cpu 71 --seed 6941
python3 experiments/threeway/verify.py "$out/threeway/proof.json" --run "$out/runs/local/run.json"
python3 "$exp/kraken_replay.py" /path/to/pinned/kraken .lake/optimization/kraken-kernel "$out/runs/kraken.json"
cp "$exp/frames.json" "$out/runs/"
python3 -m venv "$out/plot-env"
"$out/plot-env/bin/pip" install matplotlib==3.10.8
"$out/plot-env/bin/python" "$exp/animate.py" "$out/runs/frames.json" "$out/figures"
```

For the C guard, prepare the project’s normal CompCert4Lean build and CompCert frontend bridge, with the matching frontend headers as described in [GUARDS.md](GUARDS.md). The first invocation checks the positive control. The second rebuilds compiler inputs from the changed sources and requires the supplied module to prove the candidate-specific statement. Omitting the proof argument on the changed inputs runs the negative control using StockProof.lean.

```sh
lake build NautyVerified.Statement.Final
python3 experiments/optimization/c_guard.py /path/to/CompCert --stock
python3 experiments/optimization/c_guard.py /path/to/CompCert --proof /path/to/CandidateProof.lean
```

To reproduce an exploratory frame, measure the new binary alongside portable nauty on both fixed corpora, add the run paths and entrant to frames.json, and describe the strongest theorem checked for that artifact. The renderer checks graph and result digests, baseline binary identity and recorded proof or replay ELF digests. It retains earlier frames and slowdowns. The gate for accepting a C optimization is the whole-program theorem for its compiler input. The corresponding native assembly milestone is an all-input theorem composing the linked fragment with its callers.
