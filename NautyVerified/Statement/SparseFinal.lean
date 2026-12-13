import NautyVerified.Statement.SparseOf
import NautyVerified.Statement.SparseCorollaries
import NautyVerified.Build.SparseBackendRun

/-!
# The end-to-end theorem for sparse nauty

Compiling the linked sparse Csyntax program produces `Build.sparseAsm.program`.
For every input `ins` encoding a nonempty coloured graph `G` within the
harness bounds, every behavior of this assembly consistent with `ins`
terminates and writes exactly the text `render (expectedSparse G)`: the
generators, canonical labelling, orbits, canonical graph and statistics, one
decimal per line. The assembly witness is shared by all inputs.

A behaviour is consistent with `ins` (`Consistent ins`) when there is one
input text of `ins` such that the results of its `nv_getc` calls, in order,
are a prefix of the bytes of the text followed by -1 (end of input), and every
read of `nauty_kill_request` returns 0. An input text of `ins`
(`InputText ins`) is a sequence of bytes in which the numbers `ins` appear in
order, as C's `scanf("%ld")` reads them:

* before each number, any amount of white space: space, `\t`, `\n`, `\v`,
  `\f`, `\r`;
* each number is an optional `+` or `-`, then one or more decimal digits;
  leading zeros are allowed;
* between two numbers, at least one white-space byte;
* the last number ends at the end of the text or at any byte that is not a
  digit, and nothing after that byte is read.

The values are those of `ins`, which the encoding keeps well inside the range
of `long`. The text `render ins`, one decimal per line, is one such text
(`Proofs.IO.inputText_render`).
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Behaviors
open Hex.GraphIso

theorem sparsenauty_binary_correct {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins)
    {tp : X86.Asm.program} (hc : SparseCompiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) :=
  have hn' : n + 2 < Spec.SearchInf.nautyInfinity := by
    have : maxN = 65536 := rfl
    simp only [Spec.SearchInf.nautyInfinity]; omega
  sparsenauty_binary_correct_of G hn hmax hk hins hc _ (sparse_gensWords_emitted G)
    (Proofs.Search.emWordsG (Proofs.Sparsenauty.graphOf G))
    (Proofs.Search.emLawOffG (Proofs.Search.sparseSteps _))
    (Proofs.Search.emLawFirstG (Proofs.Search.sparseSteps _))
    (Proofs.Sparsenauty.sparse_emWords_root G hn hn')

private theorem exists_ok_of_resOK {α : Type} {r : Common.Errors.res α}
    (h : Source.resOK r = true) : ∃ a, r = .OK a := by
  cases r with
  | OK a => exact ⟨a, rfl⟩
  | Error e => cases h

/-- A single successful backend run supplies the assembly witness for every
graph, input stream, and behavior of the sparse harness. -/
theorem sparsenauty_compiles_and_is_correct_of_backend
    (backend_ok : Source.resOK (Build.finishSparse Build.sparseRTL.live) = true) :
    ∃ tp, Build.compile Source.sparse.fresh Source.sparse.program = .ok tp ∧
      ∀ {n k : Nat} (G : Sparse.Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
        ∀ {ins : List Int}, SparseEncodes G ins →
          ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
            ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) := by
  obtain ⟨tp, htp⟩ := exists_ok_of_resOK backend_ok
  have hc := Build.sparse_compile_of_live htp
  exact ⟨tp, hc, fun G hn hnmax hk _ hins => sparsenauty_binary_correct G hn hnmax hk hins hc⟩

/-- Correctness of the fixed x86-64 program produced from the linked sparse nauty source. -/
theorem sparsenauty_compiled_binary_correct {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi Build.sparseAsm.program) beh →
      Consistent ins beh →
        ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) :=
  sparsenauty_binary_correct G hn hmax hk hins Build.sparse_compile_eq

/-- One successful compilation supplies the same correct assembly program for every graph. -/
theorem sparsenauty_compiles_and_is_correct :
    ∃ tp, Build.compile Source.sparse.fresh Source.sparse.program = .ok tp ∧
      ∀ {n k : Nat} (G : Sparse.Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
        ∀ {ins : List Int}, SparseEncodes G ins →
          ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
            ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) :=
  ⟨Build.sparseAsm.program, Build.sparse_compile_eq, fun G hn hmax hk _ hins =>
    sparsenauty_compiled_binary_correct G hn hmax hk hins⟩

end NautyVerified.Statement
