# Proving register allocation for a sparse RTL function

Start with the [sparse allocation README](../NautyVerified/Build/SparseAllocation/README.md) for the worked C example, coverage, and the public equations. This guide describes how to generate and use those proofs.

## Run one certificate

Give the command the exact sparse RTL global name. It uses the staged checker, sets its Lean options locally, and generates declarations under that name in the current namespace. Use `as` to choose a different output name.

```lean
import NautyVerified.Build.SparseAllocationCertificate

namespace MyAllocation
certify_sparse_allocation ran_init as exampleRun

#check exampleRun.rtl_eq
#check exampleRun.regalloc_eq
#check exampleRun.validator_accepts
#check exampleRun.transf_eq
#print axioms exampleRun.transf_eq
end MyAllocation
```

From the repository root, build the generator, then check the file containing the command.

```sh
lake build NautyVerified.Build.SparseAllocationCertificate
lake env lean MyAllocation.lean
```

Check the Lean exit status as well as the axiom audit. Lean can print declarations produced by error recovery after an earlier command failed. Audits of the completed examples report only `propext`, `Classical.choice` and `Quot.sound`. Add a finished module to the [folder import](../NautyVerified/Build/SparseAllocation.lean).

## How much proof generation is automatic?

The staged command determines program sizes, worklist lengths, fuel, intermediate states and the actual number of rounds from the input. It checks range splitting, the parameter merge, XTL emission and dead-code elimination. Within each round it proves liveness, interference graph construction, location assignment, and which variables need extra instructions to move values between registers and stack memory. On a retry, the compiler inserts those instructions for all variables identified so far. The last round checks LTL emission. Each result feeds the next by an equality. The explicit form `certify_sparse_allocation out for fn` still offers a direct computation for small functions. Both methods produce the same public theorem signatures. [Range proof generator](../NautyVerified/Build/SparseRangeCertificate.lean) · [Location assignment proof generator](../NautyVerified/Build/SparseColorCertificate.lean) · [Round composition](../NautyVerified/Build/AllocationRounds.lean)

To measure the cost of allocation, profile the pinned program. The profiler runs the native allocator and replays its **iterated register coalescing** worklist. This algorithm tries to give the source and destination of a copy the same location so the copy can be removed. The profiler reports each function’s RTL instruction count, allocation rounds, coalescing worklist steps, and emitted LTL spill stores and reloads. A worklist step can also simplify a node, freeze a move, or select a potential spill. Those counts are workload measurements. Only a built `transf_eq` counts toward proof coverage.

```sh
lake build NautyVerified.Build.AllocationCertificateData NautyVerified.Build.AllocationRounds NautyVerified.Build.ColorWorkRun
lake env lean --run scripts/profile_sparse_allocation.lean
```

The measured round counts are 65 functions finishing in one round, 22 in two (including `refine_sg`), two in three and two in four. The largest one-round function has 562 RTL instructions, while the median across all 91 is 66. Across all rounds, `refine_sg` accounts for 14,685 of the program’s 33,887 coalescing worklist steps (43.3%). This measures a specific part of allocation. Peak kernel memory and time also depend on the sizes of intermediate states. [Profiler](../scripts/profile_sparse_allocation.lean)

## Checking coverage and sharing an identical body

The coverage check reads the retained RTL program and the certificates in the aggregate import. For each global it reports the instruction count, whether its certificate is available, and whether another global has the same RTL. For a completed function it checks the actual program traversal on that global. When two bodies compare equal, it asks the kernel to prove equality of the named RTL definitions. The report is TSV on standard output, ordered by instruction count. The totals go to standard error. [Coverage check](../scripts/check_sparse_allocation.lean)

```sh
lake build NautyVerified.Build.SparseAllocation
lake env lean --run scripts/check_sparse_allocation.lean
```

This matters for the two four-round functions. Both C files instantiate the same sorting template, and Lean checks that `nausparse:sortweights` and `nautil:sortparallel` have identical retained RTL. The 91 globals therefore require 90 distinct allocator runs. Lake builds the ordinary one-line certificates independently. For this pair, the `sortparallel` module imports the certificate for `sortweights`. [Sparse template use](../c/nauty-2.9.3/nausparse.c#L526) · [Other template use](../c/nauty-2.9.3/nautil.c#L448)

The second module reuses the results under `SparseAllocations.sortweights` as follows. The new equation connects the second global to the certified body, so program traversal retains both identifiers.

```lean
namespace NautyVerified.Build.SparseAllocations.sortparallel

export sortweights (rtl types allocated regalloc_eq validator_accepts transf_eq)

kernel_rfl rtl_eq : sparseRTL.live.global.«nautil:sortparallel» = .Gfun (.Internal rtl)
attribute [sparse_allocation] rtl_eq

end NautyVerified.Build.SparseAllocations.sortparallel
```

## Using the checked results

Theorem `NautyVerified.Build.sparseLTL.allocation_eq` combines all 91 pass equations in the order of the 352 retained globals. For every internal global, it uses `rtl_eq` to identify the input and `transf_eq` to identify the compiler result. For an external function or variable, the program traversal copies the definition. Lean checks the complete output list, the public names, and the entry point against `sparseLTL.program`. [Whole-program proof](../NautyVerified/Build/SparseAllocationProgram.lean)

The command adds each completed function’s four public equations to the opt-in `sparse_allocation` simp set. It also knows how CompCert walks a list of globals. For example, Lean can check this two-function fragment by rewriting with the imported proofs. This uses the same traversal as `Allocation.transf_program`.

```lean
import NautyVerified.Build.SparseAllocation.RanInit
import NautyVerified.Build.SparseAllocation.NautyZalloc

open CompCert4Lean Backend Common.AST NautyVerified.Build SparseAllocations

example (i j : ident) :
    transf_globdefs (fun _ => Allocation.transf_fundef config (Allocator.regalloc config .empty))
      (fun _ (v : Unit) => .OK v)
      [(i, sparseRTL.live.global.ran_init), (j, sparseRTL.live.global.nauty_zalloc)] =
    .OK [(i, .Gfun (.Internal ran_init.allocated)), (j, .Gfun (.Internal nauty_zalloc.allocated))] := by
  simp only [sparse_allocation]
```

## From LTL to the fixed assembly program

Branch tunneling redirects chains of jumps. Its checker stores a representative for each target and proves that every redirect agrees with CompCert’s union-find operation. Linearization then chooses a block order and validates it. The production enumerator uses hash sets for visited blocks and join points. Lean proves that a tree-set traversal makes the same membership decisions and produces the same order. The checker applies the compiler’s validator and linearization separately to each function, which lets the kernel release its intermediate data between functions. [Tunneling proof](../NautyVerified/Build/SparsePostAllocationTunnel.lean) · [Block order](../NautyVerified/Build/SparsePostAllocationFrontEnumeration.lean) · [Linearization and label cleanup](../NautyVerified/Build/SparsePostAllocationFront.lean)

The final equations check stacking and x86-64 assembly generation on those concrete outputs. The compiler-run theorem joins each result to the next pass and identifies the assembly returned by compiling the linked sparse Csyntax program. [Stacking and assembly generation](../NautyVerified/Build/SparsePostAllocationTail.lean) · [Compiler-run theorem](../NautyVerified/Build/SparseBackendRun.lean)

## Using `vcgen` and `grind` inside the allocator

`allocation_run` proves an equality for a computation in `Except`. Give it the definition of the control flow to inspect and the equations for the calls it makes. It asks `vcgen` to generate verification conditions for successful returns and errors. Lean’s `grind` engine closes those conditions with `finish`, using the local facts and branch guards. A call on an unreachable branch can be left unspecified. A reachable call needs enough evidence to determine its result. [Tactic](../NautyVerified/Build/AllocationVC.lean)

For example, initializing live ranges first enumerates the instructions and then builds predecessor lists. Here the caller supplies the two checkpoints in the opposite order. The proof works for any RTL body, register type environment, and node lookup.

```lean
import NautyVerified.Build.SparseRangeInit

open CompCert4Lean Allocator Backend NautyVerified.Build.AllocationRanges
open scoped Std.WP

example (f : RTL.function) (ty : RTLtyping.regenv) (lookup : Nat → Option Nat)
    (enumerated initial : RangeState)
    (henum : enumerateRanges f ty lookup = .ok enumerated)
    (hpred : addPredecessors enumerated = .ok initial) :
    initialRanges f ty lookup = .ok initial := by
  allocation_run [hpred, initialRanges, henum]
```

The production spill-retry proof uses the same tactic. The supplied equations identify the liveness result, location assignment, and the set of variables that need spill code. The local facts say this set contains at least one variable and that all its members belong to the original function. From those facts `grind` rules out both immediate emission and the error for an unallocatable spill temporary. The remaining branch is the next round with the accumulated spill set. `AllocationVC.resultSpec` lets that recursive call return either a value or an error. The proof establishes equality to that call without assuming its success. The successful-final-round proof instead supplies the checked emission equation and the fact that the set is empty. The same proofs are used by every staged function, including `refine_sg`. [Retry and final-round proofs](../NautyVerified/Build/AllocationRounds.lean)

The range initializer produces its own facts. It builds and checks a node index for the actual RTL body, then checks instruction enumeration and predecessor linking in groups of 32. The group checker proves each endpoint against the underlying fold and composes the groups through `List.foldlM_append`. The generated equations feed `allocation_run`; the same tactic then combines initialization, range solving, and the final parameter merge. The ordinary command and the separately built `refine_sg` module call this same generator. [Range initializer](../NautyVerified/Build/SparseRangeInit.lean) · [Fold checker](../NautyVerified/Build/FoldRun.lean) · [Range splitting](../NautyVerified/Build/SparseRangeCertificate.lean)

On the 1,223-instruction `refine_sg` of the Lean v4.37.0 pins, a standalone check of the shared initializer finished in 580 seconds and peaked at 6.14 GiB resident memory. We reran the single-computation proof on the same RTL body and toolchain under the same `-M9000` limit. Lean stopped it after 39 seconds for excessive kernel memory use. To reproduce the segmented check after building its imports, run `lake env lean -M9000 NautyVerified/Build/SparseAllocation/RefineSg/Ranges.lean`. This timing covers range initialization alone.

All 119 register-allocation rounds across the 90 distinct function bodies use the same initializer for the coalescing worklist. Its inputs are the round’s XTL function (the body with virtual registers) and its interference graph. From those it derives the active variables, the possible moves between registers, and a degree for each variable. The degree counts its neighbors competing for the same class of register. These facts determine the allocator’s initial simplify, freeze, and spill queues. The proof of that last step is one `grind only [= initial_eq, = refresh_eq, classifyNodes]`. Lookup tables and their equations are generated, including empty tables for rounds with no moves. [Input generator](../NautyVerified/Build/SparseColorInputs.lean) · [Queue proof](../NautyVerified/Build/SparseColorInit.lean)

The ordinary certificate invokes this automatically. To build the initialization separately, use the same command as the first round of `refine_sg`. Its inputs below are the function after dead-code elimination and that round’s checked interference graph.

```lean
import NautyVerified.Build.SparseAllocation.RefineSg.GraphData
import NautyVerified.Build.SparseColorStart

namespace Example
open NautyVerified.Build.RefineAllocation

certify_coloring_start first for trimmed, firstGraph

#check first.correct   -- initialColoring returns the saved production state
#check first.start_eq  -- the worklist representation decodes to that same state
#check first.valid     -- the worklist lookups agree with the function and move array
end Example
```

The worklist checker consumes the generated layout, state and proofs directly. It uses the same construction for both `refine_sg` rounds (2,479 and 2,625 variables at the Lean v4.37.0 pins). Standalone checks of the two initializations at those pins, under Lean’s `-M9000` limit, took 63 and 80 seconds, peaking at 5.18 and 5.82 GiB resident memory respectively. To reproduce the second after building its imports, run `lake env lean -M9000 NautyVerified/Build/SparseAllocation/RefineSg/LastColorStart.lean`. [First round](../NautyVerified/Build/SparseAllocation/RefineSg/FirstColorStart.lean) · [Second round](../NautyVerified/Build/SparseAllocation/RefineSg/LastColorStart.lean) · [Worklist checker](../NautyVerified/Build/SparseWorklistCertificate.lean)

XTL block emission is also shared. The checker builds a lookup table for live-range parents, proves that its root lookup agrees with the compiler, emits the body in groups of 32 RTL instructions, then checks the entry block. The final equation states that the compiler emitted the saved XTL function. [Block checker](../NautyVerified/Build/SparseXTLCertificate.lean) · [Use in `refine_sg`](../NautyVerified/Build/SparseAllocation/RefineSg/XTL.lean)

## Using checkpoints across modules

`prepare_sparse_allocation for refine_sg` publishes the exact RTL, inferred types, LTL, XTL and round witnesses in the current namespace. The checkpoint modules import these declarations. A final module imports their proofs and invokes the staged checker in the same namespace. For example, the actual spill-insertion checkpoint is supplied as `| round2.prepared => insertion_eq`. The checker supplies the expected equation for every checkpoint, composes the spill retries from the native trace, and proves `regalloc_eq` and `transf_eq`. A misspelled checkpoint or a proof for the wrong function fails elaboration. [Preparation](../NautyVerified/Build/SparseAllocation/RefineSg/Input.lean) · [Complete invocation](../NautyVerified/Build/SparseAllocation/RefineSg.lean)

For `refine_sg`, the shared range checker starts at the original queue and checks all 7,142 transitions. The spill-insertion checker handles 2,681 traversal steps. Both rounds use the shared location-table proof to check which variables need spill code, and the last round reuses it for LTL emission. The validator records the RTL/LTL block pairing before checking it. [Range worklist](../NautyVerified/Build/SparseAllocation/RefineSg/RangeSolver.lean) · [Spill insertion](../NautyVerified/Build/SparseInsertionCertificate.lean) · [Location tables](../NautyVerified/Build/ColorLookup.lean) · [Validator](../NautyVerified/Build/SparseAllocationValidation.lean)

`refine_sg` still uses separate Lake modules for the expensive stages. The coalescing worklists have explicit interval endpoints so Lake can check them in parallel and cache each proof. The interval proofs check every transition and establish that the worklist stops before exhausting the production fuel. The last round spans 12,979 transitions. [First-round plan](../NautyVerified/Build/SparseAllocation/RefineSg/ColorWorkIntervals/FirstBounds.lean) · [Last-round plan](../NautyVerified/Build/SparseAllocation/RefineSg/ColorWorkIntervals/LastBounds.lean)

## Lessons from refine_sg

- **Keep a witness and a proof.** Executing the allocator is a convenient way to obtain the exact LTL and intermediate states. A validator acceptance proof can certify a candidate even when the oracle’s return value has yet to be proved. Keep the source equality, allocator equality and validated pass equality together.
- **Locate the first expensive equation.** With `Elab.async false`, inspect the earliest diagnostic and the generated stage name. A small reproduction lets you distinguish a representation that the kernel cannot reduce from a computation that takes too much memory. In the original assignment proof, one location choice with two stack conflicts isolated a list-sort reduction problem. A proved structural merge sort fixed that case. [Sort equality](../NautyVerified/Build/AssignSort.lean)
- **Join checkpoints before expanding a compiler call.** The spill-insertion checkpoint proves an equation for `insertSpills`. The round composer expects one for `AllocationRounds.prepare`. Matching those types directly on `refine_sg` made Lean start evaluating the spill pass again. The driver now checks a small lemma with the function and spill set as variables, then applies it to the saved proof. [Round driver](../NautyVerified/Build/SparseAllocationCertificate.lean)
- **Check the original worklist, including its end.** Replaying needs the queue order, the relevant state, the consumed fuel and the stopping condition. For longer runs, check fixed intervals and use the equality at each boundary to join them. `refine_sg` needed 7,142 range transitions and 1,706 plus 12,979 coalescing worklist steps. Copying those counts or cut points into another proof would tie it to the wrong input. [Worklist generator](../NautyVerified/Build/SparseWorklistCertificate.lean) · [Concrete interval example](../NautyVerified/Build/SparseAllocation/RefineSg/LastWorklist.lean)
- **Share data that survives a transition.** Rebuilding large arrays at each step can dominate kernel checking. The certificate code uses checked lookup tables, sparse updates, and shared tree nodes. Consecutive rejected coalescing moves change two sets while preserving the graph. The rejection checker can verify those moves against one saved graph. [Snapshot representation](../NautyVerified/Build/ColorWorkSnapshot.lean) · [Rejected moves](../NautyVerified/Build/ColorWorkReject.lean)
- **Keep the compiler pinned.** A faster implementation in a proof is justified by a general equality with the production pass. The instances, traces and specialized reductions live in this repository. The verified statements still call CompCert4Lean at the revision in the Lake manifest. New adaptations of upstream definitions should follow the license sidecar pattern. [NOTICE](../NOTICE)

## Handoff to another agent

Give the agent one named RTL global, the [example module](../NautyVerified/Build/SparseAllocation/PutSg.lean) and the four public equations in the folder README. Have it report the build command, the axiom audit, and either the exact declaration it added or the earliest failing stage. Distinct globals can go in separate modules so agents can build and review them independently.

Terra is a reasonable starting point for applying a working command and auditing a small one-round function. Sol is a reasonable starting point for a staged run, a spill retry or isolating a failing stage. Designing a new representation or proving a new equivalence is a separate assignment. These assignments reflect the judgment each task needs. We have no model-specific success-rate measurements.

Examples from the completed batch include `schreier_gens` (one round, four worklist steps), `maketargetcell` (two rounds, 114 steps), and `updatecan_tr` (two rounds, 193 steps). [SchreierGens](../NautyVerified/Build/SparseAllocation/SchreierGens.lean) · [Maketargetcell](../NautyVerified/Build/SparseAllocation/Maketargetcell.lean) · [UpdatecanTr](../NautyVerified/Build/SparseAllocation/UpdatecanTr.lean)

If a changed input exposes an expensive stage, compare its input and result with the corresponding checkpoint above. If the stage already has a general checker, put its call in a separate module and pass its theorem to the prepared command. A new proof of the underlying algorithm is needed only when the existing checker cannot handle that stage.
