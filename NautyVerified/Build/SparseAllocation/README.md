# Register allocation for sparse nauty

Compiling the sparse nauty program with the pinned CompCert4Lean compiler produces a particular x86-64 assembly program, `Build.sparseAsm.program`. Lean names the compiler input `Source.sparse.program`. It is the linked C syntax tree for the sparse harness and its nauty sources. The compiler revision, flags, and target are fixed. The graph is supplied later, when the executable runs. One successful compilation therefore supplies the same assembly program for every graph in the correctness theorem. [Linked source](../../Source/Sparse.lean) · [End-to-end theorem](../../Statement/SparseFinal.lean)

## Why there are 91 proofs

Lean has checked the earlier compiler passes, through the removal of unused globals. Their output is a particular program called `sparseRTL.live`. It contains **91 internal function bodies**. RTL is CompCert’s register transfer language. Each body can use as many virtual registers as it needs to name temporary values. The allocation pass visits every internal body in the retained program, including functions that a particular run on a graph might never call. If it returns an error on any body, the whole pass returns an error. [Checked RTL](../SparseRTL.lean) · [Backend passes](../SparseBackend.lean)

Consider the actual C function `ran_init(seed)`. Its body calls `ran_init_2(seed, 0)`. Its RTL has three instructions. It puts zero in a virtual register, calls the other function with two virtual-register arguments, and returns. In the allocator’s output, the seed is already in the first integer argument register, `RDI`. The instruction producing zero writes directly to `RSI`, the second argument register. That output is written in LTL, CompCert’s location transfer language. At this stage the locations are concrete and the instructions are still compiler data in Lean. You can inspect both bodies with `#print ran_init.rtl` and `#print ran_init.allocated` after opening `NautyVerified.Build.SparseAllocations`. [C function](../../../c/nauty-2.9.3/naurng.c#L48) · [Certificate](RanInit.lean)

A larger body may have more values in use at the same time than there are registers to hold them. The allocator works out which values are still needed, which ones can share a register, and where to store the others. For example, a value used after a call must survive that call. A preserved register or a stack slot can hold it. When a value needs a stack slot, the allocator can insert stores and reloads and repeat the assignment on the changed body. [Allocation rounds](../AllocationRounds.lean)

At run time, nauty takes **vertex colours** as input. Vertices of the same colour form a cell of its initial partition. At compile time, the compiler uses **graph-coloring register allocation**. It builds an *interference graph* whose vertices represent temporaries and whose edges record conflicts over machine locations. Lean’s `findColoring` computes a **location assignment** for those temporaries. Each location is a machine register or a stack slot. [Allocation rounds](../AllocationRounds.lean)

## What Lean proves for one body

For `ran_init`, the final equation has the following form, with the project and compiler namespaces open.

```lean
Allocation.transf_function config (Allocator.regalloc config .empty) ran_init.rtl =
  .OK ran_init.allocated
```

Both sides name concrete data. Several register assignments could preserve the behavior of the same function. We need the particular one this compiler selected, because its output becomes the input to the next pass. A native run proposes that body and, where needed, the intermediate states. The command constructs proofs that Lean’s kernel checks against the compiler definitions. It also calls the production validator, which checks the proposed RTL/LTL pair. These declarations answer four different questions. [Certificate generator](../SparseAllocationCertificate.lean) · [Validator proof](../SparseAllocationValidation.lean)

| Declaration | What the equation says |
| --- | --- |
| `rtl_eq` | The function's RTL snapshot (`Build/Snapshot/Sparse/<Fn>.lean`) contains this exact input body. The whole-program proof checks by the kernel that the snapshot equals the named global in the checked sparse RTL program, so a stale snapshot is a build error. |
| `regalloc_eq` | Running the production allocator on this body returns this exact LTL body. |
| `validator_accepts` | The compiler’s validator accepts the input and output together, with the inferred types. |
| `transf_eq` | The full per-function allocation pass type-checks the input, calls the allocator, validates the result, and returns this body successfully. |

The graph algorithm has its own semantic proof. These per-function equations discharge a different premise of the end-to-end result. They establish what happened during one concrete compilation. The whole-program proof applies each equation at the corresponding entry in the list of 352 retained globals. It also checks that all 66 external functions and 195 global variables carry through in order. The resulting LTL program is the input to branch tunneling, linearization, label cleanup, stacking, and assembly generation. [Whole-program allocation](../SparseAllocationProgram.lean) · [Compiler run](../SparseBackendRun.lean) · [Graph correctness statement](../../Statement/SparseFinal.lean)

## Completed functions

All **91 of 91** internal functions have certificates. They have 90 distinct RTL bodies. The two sorting functions in the last row come from the same C template. Lean checks their RTL bodies are equal, so they share the four-round allocation proof. Each still has its own source-global equation. The aggregate imports all 91 modules. [Aggregate import](../SparseAllocation.lean)

| Allocation rounds | Functions | Examples |
| --- | ---: | --- |
| 1 | 65 | [ran_init](RanInit.lean), [shortprune](Shortprune.lean), [cheapautom_sg](CheapautomSg.lean) |
| 2 | 23 | [maketargetcell](Maketargetcell.lean), [aresame_sg](AresameSg.lean), [refine_sg](RefineSg.lean) |
| 3 | 1 | [comparelab_tr](ComparelabTr.lean) |
| 4 | 2 | [nausparse:sortweights](Sortweights.lean), [nautil:sortparallel](Sortparallel.lean) |

To see the certificate for every retained function, run the inventory from the repository root. It checks each entry against the actual compiler traversal. [Coverage check](../../../scripts/check_sparse_allocation.lean)

```sh
lake build NautyVerified.Build.SparseAllocation
lake env lean --run scripts/check_sparse_allocation.lean
```

The cost varies considerably within a round count. For example, `refine_sg` is the largest body at 1,223 RTL instructions. On its first pass through that body, the allocator identified 17 temporary variables that needed extra instructions to move their values between registers and stack memory. It inserted those instructions and ran register allocation again. Together its two register-allocation rounds account for 14,586 of the 31,390 worklist steps in iterated register coalescing across the whole program. Its separately built proofs live in the [RefineSg directory](RefineSg). [Profiler](../../../scripts/profile_sparse_allocation.lean)

The three intermediate equations for `refine_sg` are `range_split_eq`, `first_colors_eq`, and `last_colors_eq`. The first says how the allocator split temporary values into live ranges. The other two give the assignments before and after spill insertion. Lean has proved all three. They feed into this one function’s allocation proof. A body that succeeds on its first round needs only one location assignment. [Live-range equation](RefineSg/RangeSolver.lean) · [Location assignments and final composition](RefineSg.lean)

## Add or use a certificate

Create one file in this folder, using the exact RTL global name. This is the complete proof module for `ran_init`.

```lean
import NautyVerified.Build.SparseAllocationCertificate

namespace NautyVerified.Build.SparseAllocations

certify_sparse_allocation ran_init

end NautyVerified.Build.SparseAllocations
```

The 80 functions added after the first eleven needed 79 invocations of this command. The remaining function reused the four-round sort certificate. The command checks the stages of allocation and discovers how many spill retries to prove. It generates checkpoints for live-range initialization and XTL block emission from the RTL instructions. For each allocation round, the function and its interference graph determine the checked move, degree, and queue tables. A shared tactic uses `vcgen` and `grind` to prove how the stages fit together and which branch each allocation round takes. For a translation-unit-local function, use its qualified name and optionally give the output a shorter name, as in `certify_sparse_allocation «nausparse:preparemarks1» as preparemarks1`. Build your file with `lake build NautyVerified.Build.SparseAllocation.RanInit` (substituting its module name). Check `#print axioms NautyVerified.Build.SparseAllocations.ran_init.transf_eq` in a file importing the module. Add the new module to the [folder import](../SparseAllocation.lean) to include it in project coverage.

Import `NautyVerified.Build.SparseAllocation` to use all the certificates, or import one module. Every completed function exposes its four equations under `NautyVerified.Build.SparseAllocations.<name>`, including `refine_sg`. Its original names under `NautyVerified.Build.RefineAllocation` also work. The command registers the results in the `sparse_allocation` simp set. Here is a complete example.

```lean
import NautyVerified.Build.SparseAllocation.RanInit

open NautyVerified.Build SparseAllocations CompCert4Lean Backend

example : Allocation.transf_function config (Allocator.regalloc config .empty)
    ran_init.rtl = .OK ran_init.allocated := by
  simp only [sparse_allocation]
```

The same simplification can prove the allocation of a list of certified globals. For unusually large functions the command accepts independently built stage proofs, as in [RefineSg.lean](RefineSg.lean). The [technical guide](../../../docs/sparse-allocation.md) covers the profiler, how to isolate an expensive stage, and where `grind` and `vcgen` help.
