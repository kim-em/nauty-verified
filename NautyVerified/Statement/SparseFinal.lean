import NautyVerified.Statement.SparseOf
import NautyVerified.Statement.SparseCorollaries
import NautyVerified.Build.SparseBackendRun

/-!
# The end-to-end theorem for sparse nauty

Compiling the linked sparse Csyntax program produces `Build.sparseAsm.program`.
For every input encoding a nonempty coloured graph within the harness bounds,
every consistent behavior of this assembly terminates and writes exactly the
generators, canonical labelling, orbits, canonical graph and statistics in
`expectedSparse G`. The assembly witness is shared by all inputs.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Behaviors
open Hex.GraphIso

/-- Correctness of any x86-64 program that the compiler produces from the linked
sparse nauty source (`SparseCompiled tp`). For every encoding of a nonempty
coloured sparse graph within the harness bounds, every behaviour consistent
with that input terminates with exit code zero and writes `expectedSparse G`.
`sparsenauty_compiled_binary_correct` instantiates this with the program the
compiler actually returns. -/
theorem sparsenauty_binary_correct {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins)
    {tp : X86.Asm.program} (hc : SparseCompiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t Lib.Integers.Int.zero ∧ writes t = expectedSparse G :=
  have hn' : n + 2 < Spec.SearchInf.nautyInfinity := by
    have : maxN = 65536 := rfl
    simp only [Spec.SearchInf.nautyInfinity]; omega
  sparsenauty_binary_correct_of G hn hmax hk hins hc _ (sparse_gensWords_emitted G)
    (Proofs.Search.emWordsG (Proofs.Sparsenauty.graphOf G))
    (Proofs.Search.emLawOffG (Proofs.Search.sparseSteps _))
    (Proofs.Search.emLawFirstG (Proofs.Search.sparseSteps _))
    (Proofs.Sparsenauty.sparse_emWords_root G hn hn')

/-- Correctness of the fixed x86-64 program produced from the linked sparse nauty source. -/
theorem sparsenauty_compiled_binary_correct {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi Build.sparseAsm.program) beh →
      Consistent ins beh →
        ∃ t, beh = .Terminates t Lib.Integers.Int.zero ∧ writes t = expectedSparse G :=
  sparsenauty_binary_correct G hn hmax hk hins Build.sparse_compile_eq

/-- One successful compilation supplies the same correct assembly program for every graph. -/
theorem sparsenauty_compiles_and_is_correct :
    ∃ tp, Build.compile Source.sparse.fresh Source.sparse.program = .ok tp ∧
      ∀ {n k : Nat} (G : Sparse.Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
        ∀ {ins : List Int}, SparseEncodes G ins →
          ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
            ∃ t, beh = .Terminates t Lib.Integers.Int.zero ∧ writes t = expectedSparse G :=
  ⟨Build.sparseAsm.program, Build.sparse_compile_eq, fun G hn hmax hk _ hins =>
    sparsenauty_compiled_binary_correct G hn hmax hk hins⟩

end NautyVerified.Statement
