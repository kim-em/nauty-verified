import VersoManual
import NautyVerified.Statement.Isomorphism
import NautyVerified.Statement.SparseFinal
import NautyVerified.Statement.SparseCorollaries

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The manual is rendered only as HTML, whose code blocks fit 80 columns.
set_option verso.code.warnLineLength 80

#doc (Manual) "Correctness of the C" =>
%%%
tag := "correctness"
file := "correctness"
%%%

The end-to-end theorems say that the compiled program writes `expected G`. The
theorems of `HexGraphIso` say what the parts of `expected G` mean. Putting the
two together gives correctness theorems about the compiled nauty itself, with
no appeal to how faithful the Lean translation is.

# Isomorphism

Run the compiled dense program on two graphs. To find the canonical graph in
what it writes, skip the generators and the labelling and orbit blocks, and
take the setwords that follow the tag `4`:

{docstring NautyVerified.Statement.canonicalGraph}

The theorem is then the one nauty is for. Run the compiled program on
encodings of `G` and of `H`. Both runs terminate, and they write the same
canonical graph, with `G` and `H` having the same number of vertices of each
colour, exactly when `G` and `H` are isomorphic:

```lean
open NautyVerified NautyVerified.Statement Hex.GraphIso
open CompCert4Lean CompCert4Lean.Common.Behaviors

example {n k : Nat} (G H : Colored n k)
    (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {insG insH : List Int} (hG : Encodes G insG) (hH : Encodes H insH)
    {behG behH : program_behavior}
    (runG : program_behaves
      (X86.Asm.semantics Build.config xi Build.denseAsm.program) behG)
    (runH : program_behaves
      (X86.Asm.semantics Build.config xi Build.denseAsm.program) behH)
    (consG : Consistent insG behG) (consH : Consistent insH behH) :
    ∃ tG tH, behG = .Terminates tG Lib.Integers.Int.zero ∧
      behH = .Terminates tH Lib.Integers.Int.zero ∧
      (canonicalGraph n (writes tG) = canonicalGraph n (writes tH) ∧
          colorCounts G = colorCounts H ↔ Isomorphic G H) :=
  densenauty_compiled_binary_iso_iff G H hn hmax hk hG hH
    runG runH consG consH
```

The colour counts are needed because the canonical graph alone does not see
the colouring. Three isolated vertices coloured `0, 0, 1` and coloured
`0, 1, 1` have the same canonical graph but are not isomorphic as coloured
graphs. The counts come straight from the input.

The proof is short. It rewrites both outputs with
{name NautyVerified.Statement.densenauty_compiled_binary_correct}`densenauty_compiled_binary_correct`,
reads the canonical graph back out of `expected`, and applies
`HexGraphIso`'s {name Hex.GraphIso.iso_iff_canon_eq}`iso_iff_canon_eq`
through this lemma about setwords:

{docstring NautyVerified.Statement.canonWords_eq_iff}

# Automorphisms and orbits

The generators the program writes are automorphisms, and every automorphism is
a product of them. The orbit representatives it writes agree exactly when an
automorphism relates the two vertices:

{docstring NautyVerified.Statement.generators_correct}

{docstring NautyVerified.Statement.orbits_correct}

# Sparse nauty

Sparse nauty has the same corollaries for its output. It writes each row of
the canonical graph in the order of its own canonical store, so two isomorphic
inputs can produce the same rows in different orders. Rows are therefore
compared as sets, or after sorting:

{docstring NautyVerified.Statement.sortedCanonRows_eq_iff}

{docstring NautyVerified.Statement.sparseGenerators_correct}

{docstring NautyVerified.Statement.sparseOrbits_correct}
