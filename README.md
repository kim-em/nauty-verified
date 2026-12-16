# nauty-verified

**[Read the manual](https://kim-em.github.io/nauty-verified/)**

[nauty](https://users.cecs.anu.edu.au/~bdm/nauty/) computes canonical labellings of graphs: two graphs are isomorphic exactly when their canonically relabelled copies are equal. [HexGraphIso](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-graph-iso) translates dense and sparse nauty 2.9.3 into Lean and proves the translation correct ([blog post](https://kim-em.github.io/blog/2026-9-5-certified-graph-isomorphism-in-lean/)). That proof is about the Lean code, and agreement with the C was established only by testing. This repository closes the gap. Lean proves that the [CompCert4Lean](https://github.com/kim-em/compcert4lean) verified compiler compiles nauty's unmodified C sources to a fixed x86-64 program, and that every execution of that program writes exactly what the Lean implementation computes:

```lean
theorem densenauty_compiled_binary_correct {n k : Nat} (G : Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi Build.denseAsm.program) beh →
      Consistent ins beh →
        ∃ t, beh = .Terminates t Lib.Integers.Int.zero ∧ writes t = expected G
```

For every nonempty coloured graph with at most `maxN` = 65536 vertices and colours, every behaviour of the compiled program that reads the graph's encoding terminates. It writes the automorphism group generators, canonical labelling, orbits, canonical graph and search statistics computed by HexGraphIso. Sparse nauty has the same theorem. Chaining these with HexGraphIso's correctness theorems gives theorems about the compiled C itself. For example, [`densenauty_compiled_binary_iso_iff`](NautyVerified/Statement/Isomorphism.lean) says that two runs of the binary write the same canonical graph, for graphs with the same colour class sizes, exactly when the graphs are isomorphic. Everything depends only on `propext`, `Classical.choice` and `Quot.sound`.

The proofs come in three parts:

- **Compilation.** [`Build.dense_compile_eq`](NautyVerified/Build/DenseBackendRun.lean) and [`Build.sparse_compile_eq`](NautyVerified/Build/SparseBackendRun.lean) prove, with no hypotheses, that the compiler succeeds and return its output. Each pass's output is pinned by a kernel-checked equation. Register allocation is checked function by function with generated certificates ([dense](NautyVerified/Build/DenseAllocation/README.md), [sparse](NautyVerified/Build/SparseAllocation/README.md)).
- **Refinement.** A program logic over CompCert4Lean's Clight proves each C function against its HexGraphIso counterpart. CompCert4Lean's backward simulation carries the result to the assembly ([dense](NautyVerified/Statement/Final.lean), [sparse](NautyVerified/Statement/SparseFinal.lean)).
- **Correctness.** The outputs are a complete isomorphism invariant, generate the automorphism group, and give its orbits ([dense](NautyVerified/Statement/Dense.lean), [sparse](NautyVerified/Statement/SparseCorollaries.lean), [isomorphism](NautyVerified/Statement/Isomorphism.lean)).

## What is trusted

Lean's kernel; CompCert's C frontend (preprocessor, parser, elaboration); CompCert4Lean's x86-64 assembly semantics, assembly expansion and printer; the assembler and linker; the identifier renaming and C linking that combine the translation units into one program (`NautyVerified/Source/Link.lean`), as a model of what the system linker does; `io_stdio.c`; and CompCert's memory model, in which allocation never fails and the stack is unbounded. nauty reads `firstcode[0]` without writing it (nauty.c:884), so every allocation goes through the zero-filling `c/harness/zalloc.c`, and nauty's sources are unmodified (checksums in `c/nauty-2.9.3/SHA256SUMS`).

Code run during elaboration, including the register allocator, is not trusted: its output is a candidate that the kernel checks. The trust check confirms that every declaration, and each end-to-end theorem by name, depends only on `propext`, `Classical.choice` and `Quot.sound`. [What you have to trust](docs/trust.md) · [Trust check](scripts/check_trust.sh)

## Layout

| Path | Contents |
| --- | --- |
| `c/nauty-2.9.3/` | pinned nauty sources |
| `c/harness/` | `dense_main.c` and `sparse_main.c` (the verified programs' `main`), `zalloc.c`, `nv_io.h`; `io_stdio.c` for native runs only |
| `c/flags.sh` | the one build configuration |
| `c/csyntax/` | the CompCert frontend's output for each unit (generated, committed) |
| `NautyVerified/Source/` | the units as Lean terms, their linking, and the pinned Clight |
| `NautyVerified/Build/` | `nvCompile` and the proofs that the dense and sparse compiler runs produce their named x86-64 assembly programs |
| [Dense allocation](NautyVerified/Build/DenseAllocation/README.md) and [sparse allocation](NautyVerified/Build/SparseAllocation/README.md) | Per-function register allocation certificates |
| [Kraken experiment](experiments/kraken/README.md) | A separate machine-code proof for dense `isautom` calling a handwritten `nextelement` |
| `tests/fixtures/` | graphs (`.json`) and recorded harness output (`.out` dense, `.sparse.out` sparse) |
| `scripts/` | native test runner, fixture generators, trust check |
| `manual/` | the [Verso](https://github.com/leanprover/verso) source of the manual |

## Building and testing

```sh
lake build                    # Lean development
scripts/run_native.sh         # native dense and sparse harnesses against tests/fixtures
scripts/run_interp.sh         # the pinned Clight in the interpreter against tests/fixtures
scripts/run_expected.sh       # HexGraphIso's sparse search against the sparse fixtures
scripts/check_trust.sh        # all of NautyVerified uses only propext, Classical.choice, Quot.sound
```

Regenerating `c/csyntax/` and building the verified binary need a prepared
CompCert checkout and OCaml, as for CompCert4Lean's `scripts/compile_c.py`:

```sh
scripts/export_csyntax.sh COMPCERT4LEAN_CHECKOUT COMPCERT_CHECKOUT
scripts/build_binary.sh COMPCERT4LEAN_CHECKOUT COMPCERT_CHECKOUT OUT_DIR [--sparse] --check
```

To render the manual locally:

```sh
lake build NautyVerifiedManual NautyVerifiedManual.Theme
lake env lean --run manual/Main.lean --output _out   # site in _out/html-multi
```

## Lean toolchain

The project tracks every Lean release, release candidates included (currently `v4.37.0`), with
verso at the matching tag. The Hex libraries and compcert4lean stay at their pinned versions
unless the new toolchain needs a newer one. The bumps are opened by an AI agent; see
[kim-em/toolchain-bumps](https://github.com/kim-em/toolchain-bumps).

## Licence

Original work is Apache 2.0. The end-to-end theorems depend on
CompCert4Lean's compiler passes, which are under the INRIA Non-Commercial
License Agreement; see [NOTICE](NOTICE).
