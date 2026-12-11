import VersoManual
import NautyVerified.Statement.Isomorphism
import NautyVerified.Statement.SparseFinal
import NautyVerified.Proofs.Nextelement.Satisfies

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The manual is rendered only as HTML, whose code blocks fit 80 columns.
set_option verso.code.warnLineLength 80

#doc (Manual) "The machine code computes the Lean function" =>
%%%
tag := "refinement"
file := "refinement"
%%%

The compiler equations name one assembly program for each harness. This
chapter proves what those programs do: on an encoded graph, every execution
writes exactly the numbers `HexGraphIso` computes.

# Talking to the outside world

A theorem about a program's behaviour needs a precise notion of input and
output. The harness has exactly two external functions. `nv_read()` returns
the next input number and `nv_write(x)` outputs one. CompCert records every
call to an external function as an event in the program's *trace*, and its
correctness theorem preserves traces. So the input and output of the
compiled program are visible in the semantics: what it reads and writes is
the sequence of `nv_read` and `nv_write` events in its trace.

The dense input format is `n`, then the colour of each vertex, then the number
of edges, then each edge as two endpoints:

{docstring NautyVerified.Statement.Encodes}

The program cannot control what `nv_read` returns, so the theorem considers
the behaviours in which the environment actually supplies the encoding of
`G`. nauty also polls a volatile flag, `nauty_kill_request`, through which
another thread could stop the search, and the theorem assumes nobody sets it:

{docstring NautyVerified.Statement.Consistent}

The output is read off the trace:

{docstring NautyVerified.Statement.writes}

and compared with what the harness writes when nauty computes what
`HexGraphIso` computes:

{docstring NautyVerified.Statement.expected}

# A program logic for Clight

The C side of the proof is carried out on Clight, the stage just after
CompCert's frontend. The program logic is defined directly in terms of
CompCert4Lean's Clight step relation, so it needs no separate soundness
proof. A triple says that from every state satisfying the precondition,
some execution of the statement finishes in a state satisfying the
postcondition, and the postcondition sees the trace emitted on the way.
Proving a triple about a concrete function body is symbolic execution. A
`wp_step` tactic applies the rule for the next statement, `simp` evaluates its
expressions, and the leaves are closed with lemmas about the pure Lean
specification.

Each C function gets a specification phrased in terms of the corresponding
`HexGraphIso` function. Here is the smallest example, nauty's `nextelement`,
which finds the next member of a bit set:

```
int
nextelement(const set *set1, int m, int pos)
{
    setword setwd;
    int w;

    if (m == 1)
    {
        if (pos < 0) setwd = set1[0];
        else         setwd = set1[0] & BITMASK(pos);

        if (setwd == 0) return -1;
        else            return FIRSTBITNZ(setwd);
    }
    ...
    for (;;)
    {
        if (setwd != 0) return  TIMESWORDSIZE(w) + FIRSTBITNZ(setwd);
        if (++w == m) return -1;
        setwd = set1[w];
    }
}
```

{docstring NautyVerified.Proofs.Nextelement.NextSpec}

{docstring NautyVerified.Proofs.Nextelement.nextelement_satisfies}

A second lemma translates the result into `HexGraphIso`'s terms:

{docstring NautyVerified.Proofs.Nextelement.nextElem_of_nextSpec}

The same pattern runs through the whole of nauty. Refinement, target cell
selection, leaf comparison, automorphism tests, orbit joins, the recursive
search with its pruning, and the harness's reading and writing are each
proved against the `HexGraphIso` function they correspond to. Dense and sparse
nauty share `nauty.c`, which reaches graph-specific code only through a table
of function pointers. Its proofs are written once, over any table that meets
the specifications, and used for both. This part of the development is about
117,000 lines of Lean.

# From one execution to every behaviour

The specification of `main` gives one execution: the one whose `nv_read`
calls return the input, terminating with the expected output. Two facts
extend this to every behaviour of the binary:

1. Clight is deterministic once the external calls are, so an execution that
   reads the input stays on the one the specification describes. Every
   behaviour consistent with the input is that behaviour.
2. CompCert4Lean's correctness theorem gives a *backward simulation*: every
   behaviour of the compiled assembly is an improvement of a behaviour of the
   Clight program. It is instantiated with the compiler equations from the
   {ref "compilation"}[previous chapter].

Together they give the end-to-end theorems, one for each harness:

{docstring NautyVerified.Statement.densenauty_compiled_binary_correct}

{docstring NautyVerified.Statement.sparsenauty_compiled_binary_correct}

The sparse harness reads `n`, the colours, each vertex's degree, and then the
neighbour lists, and writes the canonical graph's adjacency lists in place of
dense setwords. Otherwise the statement is the same.

# The restrictions

The hypotheses of these theorems mark where the guarantee stops.

* *Size.* The graph has at least one vertex and at most
  {name NautyVerified.Statement.maxN}`maxN` = 65536 vertices and colours.
  nauty's arithmetic uses C `int`, and this bound keeps every product and
  hash sum it forms far from overflow.
* *Environment.* The input stream is the encoding of the graph, and
  `nauty_kill_request` is never set.
* *Statistics.* The search statistics are written as nauty's C types hold
  them: 32-bit or 64-bit values, wrapped. Nothing bounds the search's
  counters, but nauty never reads them back to make a decision.
* *Memory.* CompCert's memory model has unbounded memory, so allocation never
  fails and the stack never overflows. This is part of the
  {ref "trust"}[trusted base].
