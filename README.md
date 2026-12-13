# nauty-verified

A machine-checked proof, in Lean, that nauty's C code computes what
[HexGraphIso](https://github.com/leanprover/hex-graph-iso) computes, so that
HexGraphIso's correctness theorems (canonical form is a complete isomorphism
invariant; the emitted generators generate the automorphism group; orbits are
correct) hold of nauty itself and of the x86-64 program compiled from it.

**Lean proves that the linked dense and sparse nauty sources each compile successfully to a fixed x86-64 assembly program.** The two compiler equations are

```lean
Build.compile Source.dense.fresh  Source.dense.program  = .ok Build.denseAsm.program
Build.compile Source.sparse.fresh Source.sparse.program = .ok Build.sparseAsm.program
```

The inputs are the linked Csyntax trees for nauty 2.9.3 and the respective harness. Each proof follows the pinned compiler from that tree through assembly generation. The dense run retains 73 internal functions and the sparse run retains 91. For 62 of the dense functions, Lean checks that the retained RTL body matches one with an existing sparse allocation proof. The other 11 dense functions have their own certificates. [Dense compiler run](NautyVerified/Build/DenseBackendRun.lean) · [Sparse compiler run](NautyVerified/Build/SparseBackendRun.lean) · [Dense allocation certificates](NautyVerified/Build/DenseAllocation/README.md)

`densenauty_compiled_binary_correct` and `sparsenauty_compiled_binary_correct` apply directly to the respective assembly programs. For every valid input encoding a nonempty coloured graph within the harness bounds, every consistent behavior terminates and writes the generators in order, the canonical labelling, the orbits, the canonical graph, and the search statistics computed by the corresponding HexGraphIso search. The same assembly serves every graph for that harness. `densenauty_compiles_and_is_correct` and `sparsenauty_compiles_and_is_correct` each package compilation and correctness into a single existential theorem. [Dense theorems](NautyVerified/Statement/Final.lean) · [Sparse theorems](NautyVerified/Statement/SparseFinal.lean)

For sparse `refine_sg`, `NautyVerified.Build.RefineAllocation.regalloc_eq`
proves that the production register allocator returns the saved LTL function.
Lean checks live-range splitting, liveness, dead-code elimination, interference
graph construction, and the worklist steps and location assignments in both
register-allocation rounds. On its first pass, the allocator identified 17 temporary
variables that needed extra instructions to move their values between registers
and stack memory. The compiler inserted those instructions, ran register
allocation again, and produced the saved LTL function.
`RefineAllocation.transf_eq` proves that CompCert's allocation pass validates
and returns that function. Both equations are in
[`RefineSg.lean`](NautyVerified/Build/SparseAllocation/RefineSg.lean).

Most function certificates consist of the command `certify_sparse_allocation` applied to the function name. The command discovers how many allocation rounds are needed and checks their composition. The four-round sorting functions share a proof because their retained RTL bodies are equal. The allocation README gives a worked C example, and the technical guide explains the checkpoints used for `refine_sg`. [Sparse allocation README](NautyVerified/Build/SparseAllocation/README.md) · [Technical guide](docs/sparse-allocation.md)

The project checks that its theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The plan and feasibility study describe the original development. [Trust check](scripts/check_trust.sh) · [Plan](docs/PLAN.md) · [Feasibility study](docs/feasibility-2026-11.md)

## What is verified, and against what

- The C: the unmodified nauty 2.9.3 sources in `c/nauty-2.9.3/`
  (checksums in `SHA256SUMS`), built with the flags in `c/flags.sh`, with the
  harness in `c/harness/`.
- The semantics: CompCert's C semantics as ported to Lean by CompCert4Lean
  (fork: [kim-em/compcert4lean](https://github.com/kim-em/compcert4lean)).
- The compiler: CompCert4Lean's verified compiler core, whose correctness
  theorem carries the result to its x86-64 assembly.
- The reference: `Hex.GraphIso` in HexGraphIso v0.12.0.

Trusted, outside the proofs: Lean's kernel; CompCert's C frontend
(preprocessor, parser, elaboration); CompCert4Lean's x86-64 assembly semantics,
assembly expansion and printer; `scripts/align_functions.py`, which only raises each
function's start alignment in the printed assembly from 16 to 64 bytes (alignment only adds
padding between functions that is never executed, so it does not change the program's
behaviour; `scripts/check_align_diff.py` checks on every build that only `.align` lines
changed); the assembler and linker; the identifier
renaming and C linking that combine the translation units into one program
(`NautyVerified/Source/Link.lean`), as a model of what the system linker does;
`c/harness/io_stdio.c`, the block shim, and one assumption about it (below);
and CompCert's memory model, in which allocation never fails
and the stack is unbounded.

The shim (`c/harness/io_stdio.c`, header `c/harness/nv_sys.h`) owns two
buffers of `NV_CAP` = 32768 bytes, `nv_inbuf` and `nv_outbuf`, and does
nothing but `nv_sysread(buf, cap)`, which is `read(0, buf, cap)` (retried on
`EINTR`), `nv_syswrite(buf, len)`, which writes `buf[0..len)` with `write(2)`
(continuing after short writes and `EINTR`), and `nv_fail`, which prints
"nv_read: malformed input" and exits with status 2. A failed `read` or `write`
exits with status 3. A call on any other buffer, or with a length outside
`0..NV_CAP`, exits with status 4; the theorems `densenauty_shim_calls_ok` and
`sparsenauty_shim_calls_ok` show the verified program never makes one. The
model of the two calls is in `NautyVerified/Statement/IOModel.lean`. The
assumption: the verified program declares the buffers `extern volatile` and
reaches them only by volatile byte loads and stores, which CompCert's
semantics records as events; these buffers behave as ordinary memory shared
with `read(2)` and `write(2)` (a byte holds what the program or `read` last
stored there). `writes` and `Consistent` (`NautyVerified/Statement/Harness.lean`)
interpret the events that way.

All buffering, end-of-input handling, parsing and printing of numbers
(`c/harness/nv_io.c`) is verified C like the rest. The statement is about bytes.
The input is any text in which the numbers `ins` appear in order as
`scanf("%ld")` reads them (`InputText` in `NautyVerified/Statement/Harness.lean`):
each number may be preceded by white space (space, `\t`, `\n`, `\v`, `\f`,
`\r`), has an optional `+` or `-` and one or more decimal digits, leading zeros
allowed; two numbers are separated by at least one white-space byte; the last
number ends at the end of the input or at any byte that is not a digit, and
nothing after that byte is read. The values are those of `ins`, which the
encoding keeps well inside the range of `long`. The output is the text
`render (expected G)`, one decimal per line.

nauty reads `firstcode[0]` without writing it (nauty.c:884), which CompCert's
semantics treats as undefined behaviour. All allocations therefore go through
the zero-filling `c/harness/zalloc.c`; nauty's sources are not modified.

## Layout

| Path | Contents |
| --- | --- |
| `c/nauty-2.9.3/` | pinned nauty sources |
| `c/harness/` | `dense_main.c` and `sparse_main.c` (the verified programs' `main`), `zalloc.c`, `nv_io.c` (verified buffered I/O: `nv_read`, `nv_read_ints`, `nv_put`, `nv_put_ints`, `nv_flush`), `nv_io.h`, `nv_sys.h`; `io_stdio.c`, the trusted block shim linked into every native build |
| `c/flags.sh` | the one build configuration |
| `c/csyntax/` | the CompCert frontend's output for each unit (generated, committed) |
| `NautyVerified/Source/` | the units as Lean terms, their linking, and the pinned Clight |
| `NautyVerified/Build/` | `nvCompile` and the proofs that the dense and sparse compiler runs produce their named x86-64 assembly programs |
| [Dense allocation](NautyVerified/Build/DenseAllocation/README.md) and [sparse allocation](NautyVerified/Build/SparseAllocation/README.md) | Per-function register allocation certificates |
| [Kraken experiment](experiments/kraken/README.md) | A separate machine-code proof for dense `isautom` calling a handwritten `nextelement` |
| `tests/fixtures/` | graphs (`.json`) and recorded harness output (`.out` dense, `.sparse.out` sparse) |
| `scripts/` | native test runner, fixture generators, trust check |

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

## Licence

Original work is Apache 2.0. The end-to-end theorems depend on
CompCert4Lean's compiler passes, which are under the INRIA Non-Commercial
License Agreement; see [NOTICE](NOTICE).
