# A verified assembly leaf inside dense nauty

This experiment replaces `nextelement` with 73 bytes of handwritten SysV AMD64 assembly and proves that a complete caller compiled from upstream C returns the same Boolean as the pinned Lean reference. The caller is dense, undirected `isautom`. The rest of the repository continues to use its CompCert4Lean development. [Assembly](nextelement.S) · [Caller refinement theorem](Bridge.lean) · [Production dense theorem](../../NautyVerified/Statement/Final.lean)

## Run it

From the repository root on x86-64 Linux, with elan/Lake, Python 3, Clang, LLVM objdump and GNU binutils available, run

```sh
experiments/kraken/check.sh
experiments/kraken/bench.sh
```

The check fetches Kraken at `7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21`. To reuse a clean checkout of that revision, set `KRAKEN_CHECKOUT`. Both scripts use temporary build directories. The check also builds reference dependencies in the ordinary Lake cache. It recompiles the pinned HexGraphIso sources under Kraken’s `nightly-2026-09-21` in an isolated Lake project, so the assembly semantics and the original executable Lean definition appear in a single theorem. The parent project runs its own reference executable under its own toolchain. The leaf shares the parent project’s `NextSpec` verbatim. For the nightly build only, the pure bit lemmas it imports use `import Std` in place of their project-wide import. [Check script](check.sh) · [Shared specification](../../NautyVerified/Proofs/Nextelement/Spec.lean)

## What the kernel checks

- **The leaf.** Given a readable array of 64-bit setwords, a mapped return address, `0 < m`, `64*m < 2^31` and `-1 ≤ pos < 64*m`, every execution returns the least member strictly above `pos`, or `-1`. The proof covers the masked first word, arbitrarily many empty words, the nonzero precondition of `bsrq`, and both returns. It also proves preservation of memory and the callee-saved registers. [Leaf theorem](Leaf.lean) · [Word scan](Scan.lean)
- **The caller.** `linked_isautom_refines_hex` proves that execution starting at the linked `isautom` symbol terminates at the incoming return PC with RAX equal to the Boolean computed by `Hex.GraphIso.Nauty.isautom`. It covers every call to the assembly leaf, both loops, early rejection, the prologue and the epilogue. It restores RBX, RBP, R12–R15, the direction flag and the caller’s post-return stack pointer. Its memory postcondition identifies the exact possible stack writes. `linked_empty_refines_hex` handles zero vertices and proves the return without reading the graph or permutation. [Full theorem](Bridge.lean) · [Input representation](Correct.lean) · [Row iteration](Rows.lean)
- **Inputs.** For positive vertex counts the graph fits in `m` words per row, set padding bits are clear and vertex images are in range. The supplied Lean rows represent those bits. The machine precondition gives the SysV arguments, mapped stack storage and byte loads for the graph, permutation, bit table and return frame. It specifies those loads in two explicitly computed memory images immediately after the prologue and after the one outgoing return slot has been written. The call instruction writes that same address and value on every iteration. [Graph layout](Isautom.lean) · [Stack images](Correct.lean)
- **Trust.** The checker rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound` in the headline theorems. In a negative control, changing the leaf’s final XOR immediate from 63 to 62 still assembled, linked and extracted. Lean rejected the bit-index proof at the changed immediate. [Audit](Audit.lean) · [Bit-index proof](Leaf.lean)

## What changed between compiler builds

| Clang 15.0.7 configuration | Caller bytes | Stack space for locals | Current row index | Destination row |
| --- | ---: | ---: | --- | --- |
| `-O2` | 208 | 24 bytes | R15 | R14 |
| `-Os -fno-omit-frame-pointer` | 188 | 40 bytes | R14 | R15 |

Both linked, non-PIE dense harnesses use nauty 2.9.3 and the repository’s portable-word flags. The build renames the C definition inside `nautil.c`, retaining its same-translation-unit calls to the original routine. Calls from `naugraph.c`, including the tested `isautom`, resolve to the new assembly. The same leaf proof, call contract and graph induction serve both builds. The parts keyed to a build are block positions, register assignments and stack slots, including the graph-base reload in the frame-pointer build. Changes to compiler output that alter these will need proof maintenance. [Build](build.sh) · [Call site](Caller.lean) · [Frame](Frame.lean)

The extractor compares every disassembled instruction’s bytes with the ELF `.text`, checks coverage of both symbols and direct branch targets, and reads all 64 mask values from linked `.rodata`. It emits Kraken directives and physical instruction sizes. Lean checks the resulting directive addresses against the ELF addresses. Code between the two functions occupies an opaque interval in this model. LLVM’s disassembly and the extraction/normalization step are trusted in relating the theorem to the ELF. The upstream Kraken instruction model supplies the x86 semantics. [Extractor](extract.py) · [Kraken](https://github.com/AeneasVerif/kraken/tree/7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21)

Both native dense builds produced the expected output on all 52 fixtures. Going from entry through return in Kraken matched the parent toolchain’s HexGraphIso executable on 51 cases per build. These include the empty graph, every labelled simple graph and permutation on three vertices, and two 65-vertex cases that cross a setword boundary. The replay also checks saved registers and caller-owned memory. [Cases](Cases.lean) · [Replay](Replay.lean)

## Leaf timings

One run pinned to one logical CPU on an AMD EPYC 9R14 gave these medians in ns per call. Both routines received the same queries. Rows stayed cache-hot, each round used 8,192 queries repeated 256 times, and eight rounds alternated call order. Dense words contain pseudorandom bits. In the sparse distribution, approximately one in four words contains a single bit. The C baseline is the repository’s configured portable implementation built with `-O2`. [Benchmark](bench.c)

| Words per row | Distribution | C | Assembly | C time / assembly time |
| ---: | --- | ---: | ---: | ---: |
| 1 | Dense | 3.07 | 2.49 | 1.24× |
| 1 | Sparse | 1.87 | 2.79 | 0.67× |
| 8 | Dense | 3.56 | 2.48 | 1.43× |
| 8 | Sparse | 5.37 | 3.73 | 1.44× |

Sparse single-word rows favored C. These measurements cover calls to `nextelement` in isolation. A whole-search performance claim needs representative graphs and time spent in this routine.

## Production integration

The proof covers the two linked functions in Kraken. To use the assembly leaf in the production whole-program theorem, the remaining obligation is to connect a CompCert4Lean external call to the Kraken call contract. That requires relating the CompCert memory blocks for the input array to their flat addresses, accounting for the SysV stack and registers, and identifying the selected linked symbol. The repository’s bulk C proofs and the assembly experiment can then meet at their shared `NextSpec`. [C caller proof](../../NautyVerified/Proofs/Isautom/Satisfies.lean) · [Assembly call contract](Caller.lean)
