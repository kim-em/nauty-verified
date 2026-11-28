import NautyVerified.Statement.SparseOf

/-!
# The end-to-end theorem for sparse nauty

`sparsenauty_binary_correct`: the x86-64 program that CompCert4Lean compiles
from the linked C sources (`sparse_main.c`, nauty 2.9.3's sparse code and
`zalloc.c`; the binary `scripts/build_binary.sh --sparse` produces), run on the
input encoding a coloured sparse graph `G`, terminates, and writes exactly what
HexGraphIso's sparse search computes on `G` (`expectedSparse G`): the same
generators in the same order, canonical labelling, orbits, canonical graph
(with nauty's neighbour order) and statistics.

It is `sparse_binary_of_main` (`Statement/SparseOf.lean`), given that
`sparse_main`'s `main` meets `sparseMainSpec G ins`. `sparse_main_satisfies`
proves that relative to `sparsenautySpecF` (`sparsenautySpec`, keeping the
`sg` and `canong` locals freeable for `main`'s return), the emitted
generators' words and fewer than `2^31` neighbour entries in `G`;
`sparsenauty_binary_correct_of` is this theorem under those hypotheses. What
is missing (Phase 7 of docs/PLAN.md): `sparsenautySpecF` from `nauty()`'s
specification (whose post does not yet keep those two blocks freeable), the
emission laws, and the bound on the neighbour entries, which `n ≤ maxN`
alone does not give.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Behaviors
open Hex.GraphIso

theorem sparsenauty_binary_correct {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins)
    {tp : X86.Asm.program} (hc : SparseCompiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = expectedSparse G :=
  sparse_binary_of_main G hc sorry

end NautyVerified.Statement
