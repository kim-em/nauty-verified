import NautyVerified.Statement.DenseOf
import NautyVerified.Build.DenseBackendRun

/-!
# The end-to-end theorem for dense nauty

Compiling the linked dense Csyntax program produces `Build.denseAsm.program`.
For every valid encoding `ins` of a nonempty coloured graph `G` within the
harness bounds, every behavior of this assembly consistent with `ins`
terminates and writes the text `render (expected G)`: the generators in order,
canonical labelling, orbits, canonical graph and search statistics, one
decimal per line.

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

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors
open CompCert4Lean.Lib.Integers
open Hex.GraphIso

theorem densenauty_binary_correct {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) {tp : X86.Asm.program} (hc : Compiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) :=
  densenauty_binary_correct_of G hn hmax hk hins hc

/-- Correctness of the fixed x86-64 program produced from the linked dense nauty source. -/
theorem densenauty_compiled_binary_correct {n k : Nat} (G : Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi Build.denseAsm.program) beh →
      Consistent ins beh →
        ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) :=
  densenauty_binary_correct G hn hmax hk hins Build.dense_compile_eq

/-- One successful compilation supplies the same correct assembly program for every graph. -/
theorem densenauty_compiles_and_is_correct :
    ∃ tp, Build.compile Source.dense.fresh Source.dense.program = .ok tp ∧
      ∀ {n k : Nat} (G : Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
        ∀ {ins : List Int}, Encodes G ins →
          ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
            ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) :=
  ⟨Build.denseAsm.program, Build.dense_compile_eq, fun G hn hmax hk _ hins =>
    densenauty_compiled_binary_correct G hn hmax hk hins⟩

end NautyVerified.Statement
