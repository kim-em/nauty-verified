# Replacing dense nauty’s compiled nextelement

The experiment declares `nextelement` external in the verified dense Clight program, compiles the callers with CompCert4Lean, and links them with a separate object containing the 73-byte System V AMD64 implementation. It proves the whole search at the CompCert Asm level and checks the native call and return at each of the 13 direct call sites. A whole-program theorem for the modified native executable is still open.

## What Lean proves

* `densenauty_mixed_correct` covers every valid dense harness input. Every consistent behaviour terminates with exit code zero and emits the exact HexGraphIso output, including generators in order, canonical labelling, orbits, canonical graph and search statistics. The surrounding program executes Clight. On each call to the replaced function, the semantics copies the row from CompCert memory into a fresh System V frame, executes the instructions decoded from the linked leaf, and takes the result from EAX. The proof supplies all row and frame preconditions and works for every choice function for undefined flags. [Whole-search theorem](DenseMixed.lean) · [Operational semantics](Mixed.lean) · [Marshalling](Marshal.lean)
* `compiled_direct_calls` enumerates the direct calls by reducing the fixed compiler output in the kernel. `linked_calls_match_clight` relates each corresponding native CALL, leaf execution and RET to the original Clight call. It checks the result, continuation, stack pointer, preserved registers and input memory under explicit hypotheses relating the source, abstract assembly and concrete caller states. The seven callers are `firstpathnode0`, `refine1`, `isautom`, `doref`, `othernode0`, `pruneset` and `refine`. [Call theorem](Coupled.lean) · [CompCert memory injection](Injection.lean) · [Generation of the site theorems](sites.py)

* `leaf_external_properties` proves that execution of the decoded instructions satisfies CompCert’s external-function laws, including determinacy, memory extension and pointer relocation. In the fixed Asm program with this external, `external_calls_return` proves that CompCert executes the CALL and returns to the next instruction with the source result in EAX and the abstract memory preserved, given the source call certificate and its argument injection. [External-function laws](External.lean) · [Compiled call and return](ExternalTarget.lean)

* `compileExternal_eq` proves the exact compiler equation for the externalized Clight and the fixed Asm program. It checks the frontend passes and applies the original certified backend passes to the unchanged callers. `densenauty_external_clight_correct` transfers the reference run to externalized Clight, and `densenauty_external_asm_correct` uses CompCert's backward simulation to prove the same termination and output for every input-consistent behavior of CompCert Asm with the Kraken external-call provider. [Compilation equation](ExternalPipeline.lean) · [Source correctness](ExternalClight.lean) · [Asm correctness](ExternalCompile.lean)

* `densenauty_frame_asm_correct` proves the same whole-program output with an external contract quantified over every compatible flat System V frame. `external_frame_correct` realizes each modeled leaf event at the caller’s supplied row address, stack slot and return PC, and preserves its row image. [Whole-program theorem](FrameProgram.lean) · [Frame equivalence and return](ExternalFrame.lean)

The native proof starts at the CALL instruction. A whole-ELF proof still needs a simulation from CompCert Asm to the printed, assembled and linked caller instructions. That simulation must establish that every reached call places the corresponding input block and arguments in machine memory and registers, with a mapped return slot disjoint from the row. The linked layout in the call-site proof treats intervening code as opaque.

## Reproduce

From the repository root, supply the two checkouts used by the normal binary build. The CompCert4Lean checkout needs its built print bridge, and the CompCert checkout needs its configured runtime. The checker also uses GNU binutils, llvm-objdump, a system C compiler, Python and Elan with the project and Kraken toolchains. A local checkout containing the pinned Kraken commit can be supplied via `KRAKEN_CHECKOUT`. The benchmark replay fetches any missing bliss archives and verifies their pinned hashes.

```sh
experiments/hybrid/check.sh /path/to/compcert4lean /path/to/CompCert .lake/hybrid-check
```

The checker recompiles the externalized Clight and compares the complete assembly interchange with the target used in Lean. The linker resolves the undefined leaf symbol in the compiled caller object against the separate assembly object. The checker inspects the linked leaf’s byte coverage, branch targets, instruction addresses and direct-call displacements. The parser runs under Kraken’s pinned nightly. A definitional equality checks the serialized instruction tree there, then the repository toolchain checks the proofs against that tree and the same Kraken semantics. The extraction and instruction decoder are trusted tools. [Native link](link.py) · [Extraction](extract.py)

The output directory contains both executables, generated Lean programs, compiler artifacts and SHA-256 digests. [Hashes from the checked run](SHA256SUMS) The checker audits the theorem dependencies against the repository’s axiom allowlist and replays both executables against the full-output digests on the 214 graphs from the three-way benchmark. The timings and cactus plots in that benchmark were collected on its Clang builds. [Benchmark and plots](../threeway/README.md)

An earlier control build substituted the same leaf in place and padded the old function extent to preserve all other text bytes and addresses. Both that ELF and the original passed the same 214-graph replay. [In-place build](build.py)
