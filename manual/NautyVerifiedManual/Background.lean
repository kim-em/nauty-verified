import VersoManual
import NautyVerified.Statement.Isomorphism
import NautyVerified.Statement.SparseFinal

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The manual is rendered only as HTML, whose code blocks fit 80 columns.
set_option verso.code.warnLineLength 80

#doc (Manual) "nauty, and nauty in Lean" =>
%%%
tag := "background"
file := "background"
%%%

# What nauty computes

Two graphs are isomorphic when one can be turned into the other by renaming
its vertices. Deciding this is not known to be possible in polynomial time.
Even so, Brendan McKay's [nauty](https://users.cecs.anu.edu.au/~bdm/nauty/)
settles it quickly on almost every graph anyone meets in practice. Many
other combinatorial problems reduce to graph isomorphism, so nauty is used
in many places that have nothing to do with graphs. Examples include the
isotopy of Latin squares, the equivalence of codes and designs, and symmetry
breaking in SAT solvers.

nauty does more than answer yes or no. Given a graph whose vertices carry
colours, it returns

* a *canonical labelling*, a renaming of the vertices whose result, the
  *canonical graph*, is the same for any two isomorphic inputs;
* generators of the *automorphism group*, the renamings that map the graph to
  itself; and
* the *orbits* of that group, the classes of vertices that some
  automorphism maps to each other.

To decide whether two graphs are isomorphic, compute both canonical graphs and
compare them. The search behind all three answers walks a tree of
increasingly fine partitions of the vertex set. It prunes that tree hard
using the automorphisms found so far. Most of nauty's speed, and most of the
difficulty of proving it correct, comes from that pruning.

# nauty in Lean

[`HexGraphIso`](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-graph-iso)
is a translation of nauty 2.9.3 into Lean. It covers both the dense
implementation, where each row of the adjacency matrix is a bit set, and the
sparse implementation, which uses adjacency lists. The translation follows the
C closely: the same refinement procedure, target cell choices, leaf
comparisons, pruning and statistics. The hex manual's
[specification of nauty](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=nauty-algorithm)
describes exactly which function the program computes, and the
[announcement post](https://kim-em.github.io/blog/2026-9-5-certified-graph-isomorphism-in-lean/)
tells the story of the library and its `graph_iso` tactic.

The Lean implementation comes with correctness proofs. Among them:

{docstring Hex.GraphIso.iso_iff_canon_eq}

{docstring Hex.GraphIso.canon_iso}

{docstring Hex.GraphIso.Aut.complete}

Most of that proof work shows that nauty's pruning never discards the
canonical leaf.

# The gap

These theorems are about the Lean functions, and nauty itself is a C program.
The two were connected only by testing. Conformance tests run the Lean code
and the C side by side on large families of graphs, and compare the search
decisions and the outputs. On every input tried, the translation agreed with
nauty bug for bug. That is good evidence that `HexGraphIso` computes the same
function, but it is not a proof. And even with a perfect translation, a
statement about the C source says nothing directly about the machine code a C
compiler produces from it.

This project closes both gaps with theorems:

1. *Compilation.* The pinned, unmodified C sources of nauty 2.9.3, linked with
   a small harness, compile under CompCert4Lean to one particular x86-64
   assembly program. Lean proves that the compiler succeeds and names its
   output. See {ref "compilation"}[Compiling nauty, provably].
2. *Refinement.* Every execution of that assembly program on an encoded graph
   writes exactly what `HexGraphIso` computes on that graph. See
   {ref "refinement"}[The machine code computes the Lean function].
3. *Correctness.* Together with `HexGraphIso`'s theorems, the outputs of the
   compiled C are a complete isomorphism invariant, generate the automorphism
   group, and give its orbits. See {ref "correctness"}[Correctness of the C].
