import VersoManual
import NautyVerified.Statement.Isomorphism
import NautyVerified.Statement.SparseFinal
import NautyVerifiedManual.Background
import NautyVerifiedManual.Compilation
import NautyVerifiedManual.Refinement
import NautyVerifiedManual.Correctness
import NautyVerifiedManual.Trust
import NautyVerifiedManual.Next
import NautyVerifiedManual.Reproduce

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The manual is rendered only as HTML, whose code blocks fit 80 columns.
set_option verso.code.warnLineLength 80

#doc (Manual) "Verified nauty, down to the machine code" =>
%%%
authors := ["Kim Morrison"]
shortTitle := "nauty-verified"
%%%

[nauty](https://users.cecs.anu.edu.au/~bdm/nauty/) is Brendan McKay's
program for graph isomorphism. Given a graph it computes a *canonical
labelling*: a renaming of the vertices such that two graphs are isomorphic
exactly when their renamed copies are equal. Its Lean twin,
[`HexGraphIso`](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-graph-iso),
reimplements both the dense and the sparse algorithms of nauty 2.9.3 and
proves them correct. That proof is about the Lean code, not about nauty.
This project closes the gap. Lean proves that the
[CompCert4Lean](https://github.com/fanlong/compcert4lean) verified compiler
compiles nauty's unmodified C sources to a fixed x86-64 assembly program. It
then proves that every execution of that program writes exactly what the Lean
implementation computes:

```lean
open NautyVerified NautyVerified.Statement Hex.GraphIso
open CompCert4Lean CompCert4Lean.Common.Behaviors

example {n k : Nat} (G : Colored n k)
    (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List Int} (hins : Encodes G ins) :
    ∀ beh, program_behaves
        (X86.Asm.semantics Build.config xi Build.denseAsm.program) beh →
      Consistent ins beh →
        ∃ t, beh = .Terminates t Lib.Integers.Int.zero ∧
          writes t = expected G :=
  densenauty_compiled_binary_correct G hn hmax hk hins
```

Read it as follows. Take a nonempty coloured graph `G` with at most
{name NautyVerified.Statement.maxN}`maxN` = 65536 vertices and colours, and feed the program the numbers `ins` that encode it. Then every
behaviour of the x86-64 program consistent with that input terminates with exit
code zero, and the numbers it writes are `expected G`. These are the
automorphism group generators, the canonical labelling, the orbits, the
canonical graph and the search statistics, all exactly as `HexGraphIso`'s
Lean search computes them. Sparse nauty has the same theorem. Combined with
`HexGraphIso`'s correctness theorems, this means the compiled C decides graph
isomorphism. Lean checks everything here, and the results depend only on
the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The chapters tell the story in order.

* {ref "background"}[nauty, and nauty in Lean] recalls what nauty computes,
  what `HexGraphIso` proved, and the gap that remained.
* {ref "compilation"}[Compiling nauty, provably] shows that the compiler
  succeeds on nauty and returns one particular assembly program.
* {ref "refinement"}[The machine code computes the Lean function] proves that
  this program writes what `HexGraphIso` computes.
* {ref "correctness"}[Correctness of the C] chains the two into theorems about
  isomorphism, automorphisms and orbits, stated about the compiled nauty.
* {ref "trust"}[What is trusted] lists what lies outside the proofs.
* {ref "next"}[Optimizing under a theorem] looks ahead to letting AIs make
  the C faster, with the theorem as the guard rail.
* {ref "reproduce"}[Reproducing the results] has the commands.

{include 1 NautyVerifiedManual.Background}

{include 1 NautyVerifiedManual.Compilation}

{include 1 NautyVerifiedManual.Refinement}

{include 1 NautyVerifiedManual.Correctness}

{include 1 NautyVerifiedManual.Trust}

{include 1 NautyVerifiedManual.Next}

{include 1 NautyVerifiedManual.Reproduce}
