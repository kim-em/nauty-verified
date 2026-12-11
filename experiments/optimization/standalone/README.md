# Standalone dense canonical search

`build.sh` builds an x86-64 Linux executable with the same
`c/harness/dense_main.c`, `c/harness/zalloc.c`, and `c/harness/io_stdio.c`
sources and pinned nauty header as the stock dense harness. The executable
accepts coloured undirected graphs, including loops, and emits generators
in discovery order, the canonical labelling, orbit representatives, the
canonical graph, and the harness statistics. The local `densenauty.c`
adapts the harness call to the assembly search. It initializes the active
cells and orbit representatives, manages scratch memory, and fills the
caller’s result buffers and statistics. The dispatch table serves as an
options identity. The search links only the following assembly and the
adapter.

- `refine.S` refines an arbitrary valid level partition using MSB-first
  64-bit adjacency rows, active cell starts, and caller-supplied counts.
- `partition.S` selects target cells, individualizes vertices, and
  recovers the level partition.
- `search.S` drives first-path and ordinary recursion, iterates target
  vertices, and applies short and long pruning.
- `policy.S` compares refinement codes, classifies nodes, checks and
  updates the best labelling, builds automorphism and partition records,
  joins orbits, and emits generators through the harness callback. It
  shares the handwritten automorphism check in `../isautom.S`.

This executable implements the options pinned by the dense harness.
It builds the canonical graph eagerly when the best labelling changes.
Generator callbacks use the stock six-argument `userautomproc` ABI.

From the repository root, build and compare output using a stock dense
harness binary and the Lean corpus generator used by the three-way tests.

```sh
experiments/optimization/standalone/build.sh
python3 experiments/optimization/standalone/check_dense.py path/to/stock-dense
```

`check_dense.py` compares all output tags byte for byte on the repository
corpus and fixtures plus 600 generated cases. `check_refine.py` separately
compares refinement and partition routines against stock nauty.
`check_search.py` exercises the recursion and pruning interfaces.
Two independent x86-64 builds with GCC 11.5.0 and GNU ld 2.41 produced the same ELF, SHA-256 `5f972bfe6765bf7d93ff219c1e7230fd209d70acca801e86c72e6590738b45c6`. Its complete outputs matched the 214-graph reference corpus and the 750 stock comparisons. The whole-executable refinement theorem remains open. [Linked component proofs](../standalone-proof/README.md)
