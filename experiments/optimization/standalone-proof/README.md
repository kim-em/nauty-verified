# Verification of the linked standalone search

The full-image checker decodes the handwritten x86-64 search from the supplied ELF and checks every instruction address in Kraken. Its entry-to-return theorems use explicit array, register and stack representations. Lean checks execution inside the same instruction image used by the recursive caller. [Layout and embedding](SearchLayout.lean) · [ELF decoder](extract_search.py)

* A direct call in `nv_refine` partitions a cell using a singleton splitter, executes every swap in HexGraphIso’s order and returns to the linked continuation with the result and the caller’s stack pointer. [Call-site proof](SearchCorrect.lean)
* For a non-singleton splitter, the linked multiword count loop computes the cardinality of its intersection with an adjacency row, stores the count for the vertex, and increments the corresponding bucket. [Linked count and bucket write](SearchCount.lean)
* The target-policy callback executes both the first-path and off-path branches. The proof identifies the updated state fields, the target hint, and the skip condition used by HexGraphIso’s `chooseTarget`. [Linked callback](SearchPolicy.lean) · [Target selection rule](PolicyReference.lean)
* The short-pruning routine intersects the complete target with the most recently saved representative set and returns with the caller’s stack restored. The proof covers every word and preserves all loads outside the target. [Short-pruning proof](Prune.lean)
* On backtracking, `nv_recover_ptn` updates the entire partition array as `recoverPtn` specifies and returns with the other data and registers preserved. [Linked recovery](RecoverSearch.lean)
* The child dispatch initializes the four recursive arguments. A signed backjump restores the stack, executes RET, and writes the child’s returned level into the parent node. [Recursive call and return](SweepSearch.lean)
* The isautom call tests the permutation against every required graph edge, follows either Boolean result through the epilogue, and returns the same answer as HexGraphIso on the harness graph domain. [Linked automorphism theorem for coloured graphs](SearchAutom.lean)
* For a possible automorphism, the classification proof follows the call and return through the branch taken on its Boolean answer. For a canonical mismatch, the proof follows the unsigned comparison of the first differing words through the return to the bad-leaf or better-candidate branch. The row-construction invariant and the eventual generator and canonical updates remain open. [Automorphism classification](LeafClassify.lean) · [Canonical comparison](CanonicalLeaf.lean)
* The refinement controller checks the current cell count, scans the active bitset from its hint with wraparound, and erases the chosen splitter from that bitset. The recursive node initializes its target array to the representation of the empty vertex set. [Active-set controller](RefinePicker.lean) · [Recursive target](NodeTarget.lean)
* The generator dispatch places the permutation pointer, vertex count and other callback arguments in the System V registers. [Callback dispatch](EmitDispatch.lean)
* The canonical-update counter increments modulo 2⁶⁴, including carries above bit 31. A 32-bit version of this instruction fails the checker. [Counter proof](SearchCounters.lean)

From the worktree root, with the repository’s pinned Lean dependencies installed:

```sh
experiments/optimization/standalone/build.sh .lake/standalone-dense
experiments/optimization/standalone-proof/check_search.sh .lake/standalone-dense
```

The checker uses Kraken at `7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21` and the pinned HexGraphIso sources. Set `KRAKEN_CHECKOUT` to reuse a local Kraken checkout at that commit. The decoder and symbol-location tools are trusted. The checker prints the SHA-256 of the ELF it audited.

The full-trace proof still needs invariants connecting these entry states across refinement and recursive descent, pruning, canonical updates, ordered callbacks and the harness.
