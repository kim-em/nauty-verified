import NautyVerified.Statement.SparseOf
import NautyVerified.Statement.SparseCorollaries

/-!
# The end-to-end theorem for sparse nauty

`sparsenauty_binary_correct`: the x86-64 program that CompCert4Lean compiles
from the linked C sources (`sparse_main.c`, nauty 2.9.3's sparse code and
`zalloc.c`; the binary `scripts/build_binary.sh --sparse` produces), run on the
input encoding a coloured sparse graph `G`, terminates, and writes exactly what
HexGraphIso's sparse search computes on `G` (`expectedSparse G`): the same
generators in the same order, canonical labelling, orbits, canonical graph
(with nauty's neighbour order) and statistics.

It is `sparsenauty_binary_correct_of` (`Statement/SparseOf.lean`) at the
emitted generators of `Sparse.runColored G` and their words `emWordsG`, which
have the emission laws (`sparseSteps`).
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Behaviors
open Hex.GraphIso

theorem sparsenauty_binary_correct {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins)
    {tp : X86.Asm.program} (hc : SparseCompiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = expectedSparse G :=
  have hn' : n + 2 < Spec.SearchInf.nautyInfinity := by
    have : maxN = 65536 := rfl
    simp only [Spec.SearchInf.nautyInfinity]; omega
  sparsenauty_binary_correct_of G hn hmax hk hins hc _ (sparse_gensWords_emitted G)
    (Proofs.Search.emWordsG (Proofs.Sparsenauty.graphOf G))
    (Proofs.Search.emLawOffG (Proofs.Search.sparseSteps _))
    (Proofs.Search.emLawFirstG (Proofs.Search.sparseSteps _))
    (Proofs.Sparsenauty.sparse_emWords_root G hn hn')

end NautyVerified.Statement
