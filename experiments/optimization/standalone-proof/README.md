# Verification of the linked standalone search

The full-image checker decodes the handwritten x86-64 search from the supplied ELF and checks every instruction address in Kraken. Its entry-to-return theorems use explicit array, register and stack representations. Lean checks execution inside the same instruction image used by the recursive caller. [Layout and embedding](SearchLayout.lean) · [ELF decoder](extract_search.py)

* When refinement picks a singleton splitter, the cell proof starts at the split CALL, executes the swaps, returns and proves the caller’s updates to the active set, partition, cell count, hint and code agree with `trivialCell`. [Singleton-splitter cell operation](TrivialPolicy.lean)
* For a non-singleton splitter, the linked counting pass visits every label in the cell, computes the multiword intersection, updates its histogram and min/max, and stops after the inclusive cell end. Reading any bin from the resulting native memory gives the multiplicity of that neighbour count in HexGraphIso’s `countsOf` when the bins start at zero. Its input contract supplies the mapped buffers and scratch reads at the predicted writes. [Cell counting pass](CountPass.lean) · [Physical histogram](CountBins.lean)
* The target-policy callback executes both the first-path and off-path branches. The proof identifies the updated state fields, the target hint, and the skip condition used by HexGraphIso’s `chooseTarget`. [Linked callback](SearchPolicy.lean) · [Target selection rule](PolicyReference.lean)
* Both pruning routines have entry-to-return theorems. Long pruning scans the full workspace, tests the fixed-point subset for each entry and intersects with that entry’s representatives when the test succeeds. Both routines preserve loads outside the target. [Short pruning](Prune.lean) · [Long pruning](LongPrune.lean)
* On backtracking, `nv_recover_ptn` updates the entire partition array as `recoverPtn` specifies and returns with the other data and registers preserved. [Linked recovery](RecoverSearch.lean)
* The child dispatch initializes the four recursive arguments. A signed backjump restores the stack, executes RET, and writes the child’s returned level into the parent node. [Recursive call and return](SweepSearch.lean)
* The isautom call tests the permutation against every required graph edge, follows either Boolean result through the epilogue, and returns the same answer as HexGraphIso on the harness graph domain. [Linked automorphism theorem for coloured graphs](SearchAutom.lean)
* For a possible automorphism, the classification proof follows the call and return through the branch taken on its Boolean answer. When canonical codes tie off the first path, the proof starts at the comparator call, builds the relabelled words from graph and labelling memory and proves the exact equal, better or worse destination. The surrounding generator and canonical updates remain open. [Automorphism classification](LeafClassify.lean) · [Canonical classification from CALL](CanonicalEqual.lean)
* The refinement controller checks the current cell count, scans the active bitset from its hint with wraparound, and erases the chosen splitter from that bitset. A well-founded induction relates the native outer loop to the reference fuel, conditional on a complete splitter pass. The cell-walk induction still needs the per-cell updates to preserve its representation. [Outer loop](RefineController.lean) · [Cell walk](RefineWalk.lean)
* The recursive node initializes its target array to the representation of the empty vertex set. [Active-set controller](RefinePicker.lean) · [Recursive target](NodeTarget.lean)
* The generator dispatch places the permutation pointer, vertex count and other callback arguments in the System V registers. [Callback dispatch](EmitDispatch.lean)
* The canonical-update counter increments modulo 2⁶⁴, including carries above bit 31. A 32-bit version of this instruction fails the checker. [Counter proof](SearchCounters.lean)

From the worktree root, with the repository’s pinned Lean dependencies installed:

```sh
experiments/optimization/standalone/build.sh .lake/standalone-dense
experiments/optimization/standalone-proof/check_search.sh .lake/standalone-dense
```

The checker uses Kraken at `7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21` and the pinned HexGraphIso sources. Set `KRAKEN_CHECKOUT` to reuse a local Kraken checkout at that commit. The decoder and symbol-location tools are trusted. The checker prints the SHA-256 of the ELF it audited.

The full-trace proof still needs invariants connecting these entry states across refinement and recursive descent, pruning, canonical updates, ordered callbacks and the harness.
