import VersoManual

open Verso.Genre Manual

set_option pp.rawOnError true
-- The manual is rendered only as HTML, whose code blocks fit 80 columns.
set_option verso.code.warnLineLength 80

#doc (Manual) "What is trusted" =>
%%%
tag := "trust"
file := "trust"
%%%

Every theorem in this manual is checked by Lean's kernel. A trust check
confirms that each constant in the development depends only on the standard
axioms `propext`, `Classical.choice` and `Quot.sound`. This rules out `sorry`,
`native_decide` and any axiom added by a dependency or a metaprogram. The
end-to-end theorems are about the following objects.

* *The C.* The unmodified nauty 2.9.3 sources, checked against
  `SHA256SUMS`, built with the flags in `c/flags.sh`, together with the
  harnesses in `c/harness/`.
* *The semantics.* CompCert's C semantics, as ported to Lean by
  CompCert4Lean.
* *The compiler.* CompCert4Lean's compiler core, run on the linked program,
  with every pass's output pinned by a kernel-checked equation.
* *The reference.* `Hex.GraphIso` from `HexGraphIso` v0.12.0.

Some things remain outside the proofs and are trusted:

* Lean's kernel;
* CompCert's C frontend: preprocessor, parser and elaboration into `Csyntax`;
* CompCert4Lean's x86-64 assembly semantics, the expansion of its
  pseudo-instructions, and its assembly printer;
* the system assembler and linker;
* the identifier renaming and C linking that combine the translation units
  into one program, as a model of what the system linker does;
* `io_stdio.c`, the few lines that implement `nv_read` and `nv_write` with
  `stdio` for native runs;
* CompCert's memory model, in which allocation never fails and the stack is
  unbounded.

Running code is not trusted. The register allocator, the compiler passes, the
proof-generating metaprograms, Lean's compiler and interpreter, and tactics
such as `simp`, `grind` and `vcgen` are all used to *find* proofs. What they
find reaches the environment only as declarations that the kernel checks.
