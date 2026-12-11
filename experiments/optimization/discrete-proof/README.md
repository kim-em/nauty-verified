# Verifying the discrete assembly search

Run from the repository root.

```sh
experiments/optimization/build.sh
experiments/optimization/discrete-proof/check.sh
experiments/optimization/discrete-proof/check.sh .lake/optimization/discrete
experiments/optimization/discrete-proof/check_machine.sh .lake/optimization/discrete
experiments/optimization/discrete-proof/check_machine.sh --whole .lake/optimization/discrete-kraken
```

The check assembles the current `discrete.S` with the generated stats offsets,
checks the encoding of every instruction in the reviewed block, and checks
the Lean theorem with the project's axiom audit. Optional ELF files are checked
against the same encoding. In the linked executable this checks the actual
instruction bytes at offsets `0x86` to `0xb7` from `densenauty`.

`storeOperand_correct` proves that for arbitrary 32-bit label values and
arbitrary 64-bit graph words, the loop starting at a word-aligned column below
`n < 2^32` reaches the store after consuming exactly
`min(64, n - start)` columns. It proves each bit of RAX at the store equals the
corresponding nauty MSB-first adjacency bit under the supplied label lookup,
and that the trailing bits of a partial word are zero. The proof includes the
updated column, both back-edge conditions, the bit selected by register-form
BT, the carry input to ADC, and the masked NEG/SHL count.

The byte checker anchors a manually reviewed mapping into the Lean model.
Lean models the label and graph loads as functions from indices to words.
The byte checker trusts objdump to report the symbol-relative instruction
bytes. Instruction decoding and interpretation are outside Lean.

`DiscreteReference.lean` proves the complete HexGraphIso reference output
for every nonempty discrete starting partition. The search terminates at
the root with the starting label, singleton orbits, no generators, and
one node and canonical update. It records the root refinement code. For
coloured graph inputs, `expected_canon_discrete` gives the complete harness
serialization and `canon_adj_discrete` identifies each canonical adjacency
bit by applying the starting label to both coordinates.

The linked-machine check extracts the partition and root-statistics prefix
from the ELF, checks the reviewed bytes and the resolved external branch
displacement, and verifies the resulting program and layout with pinned
Kraken. The extractor trusts LLVM objdump for instruction decoding and checks
its byte ranges against the ELF's `.text` contents. The verified interval starts
at `densenauty` and ends before the stack argument load at offset `0x60`.

`linked_discrete_prefix` proves from the initial memory image, for every
`n < 2^31`, that the prefix reaches this endpoint with each orbit slot equal
to its vertex index and all eight written stats fields equal to their root
values. It preserves the direction flag, every general-purpose register
except RAX and R10, and all memory loads over bytes disjoint from the writes.
The memory hypotheses state that the partition is zero-filled, the orbit and
stats slots are backed by memory, and the affected regions are disjoint.
`linked_prefix_refines_reference` uses `run_discrete` to relate the orbit and
stats loads at the endpoint to the HexGraphIso search output.

## x86-64 System V call review

The pinned C harness calls
`densenauty(g, lab, ptn, orbits, &options, &stats, m, n, canong)`.
The first six arguments arrive in RDI, RSI, RDX, RCX, R8 and R9. At entry the
return address is at RSP, with the low 32 bits of `m` and `n` at RSP+8 and
RSP+16 and `canong` at RSP+24. The read of `canong` from RSP+32 is after
the push of R12. RBX and R12 are saved and restored in reverse order.
The unsupported-partition tail jump reaches `exit` before any push. STOSQ
advances by eight bytes with the direction flag clear, as required at call
boundaries by the ABI.

The successful path uses the assumption that the input and output arrays
and stats block are valid and disjoint, `m = ceil(n/64)`, the label array is
a permutation of `0..n-1`, every partition entry is zero, and the caller
provides the fixed dense options from the harness. For the serialized
harness result, signed C arithmetic such as the `m*n` loop limit also needs
to be in range.

## Whole linked routine

The `--whole` check decodes every instruction in the linked `densenauty` symbol. The `discrete-kraken` build uses BTC in place of register-form BT, which the pinned Kraken lacks. BTC changes a scratch register that the next iteration overwrites. Both builds use the same C harness. The full proof and its machine address layout are checked afresh against the supplied ELF. As a negative control, changing the linked ADC to ADD kept the instruction decodable and caused the first carry-dependent proof to fail. A local Kraken checkout at the pin can be supplied via `KRAKEN_CHECKOUT`.

`linked_discrete_return` proves execution from the entry instruction through RET for a valid discrete call image with `n < 2^31`. The proof covers both stack writes, all iterations and canonical stores, unsigned readback of every output word, the saved registers, direction flag, stack pointer, and preservation of every load disjoint from the writes. [Entry and return](DiscreteRoutine.lean) · [Row and word loops](DiscreteSearch.lean) · [Bit semantics](DiscreteBits.lean)

`linked_return_refines_reference` specializes this result to nonempty coloured graphs whose starting partition has one cell per vertex. The label and graph representation hypotheses describe input memory. At the caller’s return PC the label, orbits, statistics and every canonical adjacency bit in memory agree with the actual HexGraphIso search output, including zeros past the last vertex. The HexGraphIso generator sequence is empty. `expected_canon_discrete` separately identifies the serialized reference output. The C harness that creates the buffers, calls the routine and emits this serialization is outside the linked routine theorem. General backtracking search remains open. [Returned values](DiscreteRoutineReference.lean) · [Reference serialization](DiscreteReference.lean)
