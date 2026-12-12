# Proof-guarded optimization

A candidate enters the performance series for its track once Lean proves that the candidate produces the complete HexGraphIso output for every valid graph in the track’s domain. Each proposed change must pass its own proof before timing. A helper theorem, interpreter replay, or agreement on the benchmark corpus is useful during proof development. Each leaves the candidate outside that series until the full theorem passes. The [initial experiments](README.md) and their six-frame animation remain available with their original proof labels.

| Candidate | Strongest whole-program result | Eligible for its next optimization |
| --- | --- | --- |
| Stock dense C | All harness outputs at CompCert Asm under the documented toolchain and I/O assumptions | Yes |
| Word-window refine (`c/opt/naugraph.c`) | All harness outputs at CompCert Asm, same assumptions as stock; it is now the repository's dense program ([Track 1](TRACK1.md)) | Yes |
| SWAR-modified C | Dropped: 0.83× stock under CompCert4Lean (helper not inlined at O0); whole-program theorem not pursued | No |
| C with handwritten `nextelement` | All harness outputs at CompCert Asm with the Kraken leaf. Whole linked-ELF theorem open | No |
| Handwritten dense search | Whole linked-ELF theorem open | No |

## C

The stock baseline passes. The guard runs the CompCert frontend on all seven C files, links those Csyntax terms, and audits a theorem about the compiler result of that exact program. Its proposition covers successful compilation, termination of every input-consistent behavior, and all output including generator order and statistics. After success, the guard recomputes and prints the assembly from those same terms. The ELF uses the repository's ordinary stdio provider and CompCert runtime. This follows the repository's existing trust boundary for the C frontend, assembly printer, system assembler and linker, I/O, and execution environment. [Acceptance theorem type](Candidate.lean) · [Source guard](c_guard.py) · [Trusted components](../../README.md)

The prepared-search Clang timer wraps the call to densenauty and changes the executable. The guarded runner instead times fresh processes of the exact built ELF, including startup and I/O. This is a separate series. In the stock run, all 1,284 executions across 214 graphs returned the expected complete output. The report records the timed ELF, emitted assembly interchange, printed assembly, and symbol-map hashes. The runner builds and audits each entrant in the same invocation, checks input and output digests, and publishes a result directory only after all comparisons pass. There is no speedup estimate from the stock run alone. [Guarded stock run](guarded-stock/run.json) · [Raw observations](guarded-stock/samples.csv) · [Runner](guarded.py)

For the proposed SWAR change, Lean checks the regenerated Clight helper for every unsigned 64-bit input and the single-word and multiword counting code at all four replacement sites. Lean also checks that the actual temporaries at each counting site satisfy the nonaliasing premises. The helper reuses the removed private byte-count table’s identifier. Lean checks that every untouched Clight definition, the global identifier order and the symbol-to-block map match stock. The remaining work is to lift the counting proofs through both complete refinement functions, reuse the search proof and certify the changed compiler result. The stock proof fails on this candidate before the guard emits an ELF. [Helper and caller rule](swar-proof/PopcountClight.lean) · [Single-word counting](swar-proof/Refine1Count.lean) · [Multiword counting](swar-proof/RefineCount.lean) · [Linked program comparison](swar-proof/StableLink.lean)

Use a configured CompCert checkout with its runtime and the repository’s CompCert4Lean bridge. The stock proof checks exact frontend program identity. The glibc FILE declaration on our host differed from the one used for the pinned terms. This single pinned upstream header reproduced the stock frontend inputs on the measured machine. The Lean check still decides whether the actual regenerated program matches.

```sh
guard=experiments/optimization
headers=.lake/guard-headers
mkdir -p "$headers/bits/types"
curl -fLsS https://raw.githubusercontent.com/bminor/glibc/04e750e75b73957cf1c791535a3f4319534a52fc/libio/bits/types/struct_FILE.h -o "$headers/bits/types/struct_FILE.h"
echo "5e9432ad4ca91afc6849cc610093b81721f425e24f38bb60e756ffa37a09a075  $headers/bits/types/struct_FILE.h" | sha256sum -c -
python3 "$guard/c_guard.py" /path/to/CompCert -I "$headers" --check-swar
python3 "$guard/guarded.py" /path/to/CompCert .lake/guarded-stock -I "$headers" --cpu 71
```

For a changed C program, pass `--candidate-proof /path/to/Proof.lean` to guarded.py. The module must supply `NautyVerified.Optimization.Candidate.accepted` at the exact type in Candidate.lean. The runner builds stock and candidate, then interleaves them on the same cases and CPU. Add `--swar-lemmas` if the candidate proof imports the SWAR proof modules. Use an available CPU and a new output directory.

For the sparse program, `c_guard.py --sparse [CANDIDATE]` regenerates the sparse program's seven units with the nausparse.c rewrite (default `hitlist`, which is `c/opt/nausparse.c`) and audits `NautyVerified.Optimization.SparseCandidate.accepted` at the type in SparseCandidate.lean. The default proof module is SparseProof.lean. `--build DIR` then emits `DIR/sparse`.

## Hybrid assembly

The 73-byte `nextelement` replacement has a whole-search theorem at the CompCert Asm level. Lean checks the compilation equation for the externalized Clight program and proves all outputs agree with HexGraphIso. Each external call executes the Kraken instructions decoded from the linked leaf. The result holds for every System V caller frame representing the CompCert row and arguments, including the caller’s chosen return address. All 13 native call sites have local proofs. A theorem for the entire linked native executable still needs a simulation establishing that the compiled native callers reach those sites with the required memory and register relation. The standalone build now checks the handwritten isautom routine from entry through RET. Substituting it into a hybrid build would require attaching that proof to the bytes and caller frames of the hybrid artifact. [Hybrid theorems and reproduction command](../hybrid/README.md) · [Arbitrary-frame search theorem](../hybrid/FrameProgram.lean)

## Standalone assembly

The general-input executable now has an independent handwritten search. Equitable refinement, target selection, individualization, backtracking, pruning, orbit joining, canonical updates and ordered generator emission are implemented in x86-64. It uses stock dense_main.c, the stock zero-filling allocator and the stock I/O provider. A C adapter initializes the assembly search, supplies a finish callback that updates floating-point group size, and copies results into the harness output buffers. The stock harness writes generators through its callback. It links no nauty search objects. Complete outputs matched the recorded HexGraphIso digests on all 214 benchmark graphs. A separate 600 generated cases exercise relabellings, loops, symmetries and word boundaries against stock nauty. [Standalone implementation and exact reproduction](standalone/README.md)

The full-image checker verifies the linked automorphism check, canonical comparison, both pruning routines and partition recovery. It also checks the counting pass for a non-singleton splitter, the singleton-splitter cell operation, and child dispatch and backjump. The outer refinement induction still requires a proof that each complete splitter pass preserves its representation. The rewrite previously used 32 bits for the canonical-update statistic, while stock and the output contract use 64. The repaired increment is checked across carries and wraparound. The end-to-end guard still needs refinement and node/sweep invariants, ordered callback traces, and composition with the harness from its initial state. The formal input domain uses coloured undirected graphs without self-loops. Some comparison cases exercise additional inputs. [General search proofs](standalone-proof/README.md) · [Input and output contract](../../NautyVerified/Statement/Harness.lean)

The older discrete-start specialization has its own restricted theorem and archived benchmarks. [Earlier discrete specialization](discrete-proof/README.md)
