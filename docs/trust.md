# What you have to trust

This note is for a reader who wants to check the end-to-end theorems without
reading the certificate generators. It says what is trusted, how the proofs
about concrete compiler runs are produced, and why running unverified code
during elaboration does not enter the trusted base.

## The trusted base

The README lists what lies outside the proofs: Lean's kernel, CompCert's C
frontend, CompCert4Lean's x86-64 assembly semantics, expansion and printer, the
assembler and linker, the linking model in `NautyVerified/Source/Link.lean`,
`io_stdio.c`, and CompCert's memory model. Everything else is a definition that
the kernel has checked. In particular, the following are **not** trusted:

- Lean's compiler, interpreter, and `@[implemented_by]` code;
- the register allocator, the compiler passes, and every other program run
  during elaboration;
- the metaprograms in `NautyVerified/Build/` that generate proofs;
- elaborator tactics such as `simp`, `grind` and `decide`.

Their outputs reach the environment only as declarations passed to `addDecl`,
and the kernel checks each one.

## How a compiler run becomes a theorem

Each compiler equation, for example

```lean
Build.compile Source.sparse.fresh Source.sparse.program = .ok Build.sparseAsm.program
```

names concrete data on both sides. No general theorem can supply it. The
equation records what one compiler run on one program returned. A proof
therefore has to evaluate that run. The project uses two kinds of proof.

1. **`kernel_rfl`** (`Source.addKernelRfl` in
   `NautyVerified/Source/Unit.lean`) adds `lhs = rhs` with the proof term
   `Eq.refl lhs`. The elaborator does not reduce anything. The kernel checks the
   equation by evaluating both sides to a common normal form.
2. **`kernel_run`** (`NautyVerified/Build/KernelRun.lean`) is for passes that
   use well-founded recursion. The kernel does not unfold `WellFounded.fix`
   efficiently, because its `Acc` proofs block reduction. `kernel_run` rewrites
   each definition that the pass uses to an equal definition in which
   `WellFounded.fix` is replaced by a version that first supplies a million
   `Acc.intro` steps before falling back to the original proof. Since `Acc` is a
   proposition, the two versions are definitionally equal by proof irrelevance,
   and `fix_eq : @WellFounded.fix = @fix` is proved by `rfl`. Each rewritten
   definition gets its own equality theorem, and the run on the concrete input
   is then checked with `kernel_rfl`. Optional `using` rules substitute faster
   definitions, such as a structural merge sort for a list sort, through
   theorems that equate them with the production definitions for all inputs.

Large runs are split into stages. A stage's equation connects its input to its
output, and the proofs are chained with `Eq.trans`. The allocator proofs follow
this pattern throughout. Each round proves equations for liveness, coloring,
spill selection and spill insertion, and `AllocationRounds.retry` and
`AllocationRounds.completeRound` join the rounds into the equation for
`regalloc`. The fuel arguments in those joins match the 40-round bound in
CompCert4Lean's `allocate`.

## The oracle pattern

To state a stage's equation, a generator needs the stage's output, for example
the allocated LTL body or the coloring after round 2. It obtains it by running
the production code in compiled Lean during elaboration
(`SparseAllocationInputs.readInput`). The value is then written into the
environment as an ordinary definition, and the equation relating it to the
input is proved as above. The source of the input is checked in the same way.
`rtl_eq` proves that the saved RTL body is the one in the program produced by
the checked earlier passes.

If the compiled run were wrong, whether because of a bug in the allocator, Lean's
compiler, or an `@[implemented_by]` override, the kernel would reject the
equation and the build would fail. The run supplies a candidate answer. It never
supplies evidence.

Register allocation also passes CompCert's verified validator. `transf_eq`
holds because the allocation pass calls the allocator and the validator accepts
the pair, and `validator_accepts` is itself a kernel-checked evaluation. This is
CompCert's translation-validation design. The semantic preservation proof
depends on the validator, not on the allocator's algorithm.

## `Elab.async false`

The staged generators check the message log after each stage
(`atStage` in `SparseAllocationCertificate.lean`) so that a failure is
reported at its first failing stage rather than as a cascade. With asynchronous
elaboration, a declaration's proof may be checked after the generator has moved
on, so the log does not yet contain its error. Turning it off affects
diagnostics and parallelism within a file. It does not affect soundness. A
failed check fails the build either way.

## Checking the claim

`scripts/check_trust.sh` builds the development and runs
`scripts/check_trust.lean` on the compiled environment. It checks three things:

- no `NautyVerified` module declares an axiom;
- every constant declared in a `NautyVerified` module depends only on
  `propext`, `Classical.choice` and `Quot.sound`;
- each end-to-end theorem exists, and its axiom closure, computed by
  `collectAxioms`, the function behind `#print axioms`, is within the same three
  axioms.

The second check walks the dependency graph itself, independently of
`collectAxioms`. It therefore catches `sorry` (`sorryAx`), `native_decide`
(`Lean.ofReduceBool`), and any axiom that a metaprogram could add directly
through `addDecl`, which no source-level search would find.
