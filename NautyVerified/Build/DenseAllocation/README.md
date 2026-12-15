# Register allocation for dense nauty

The dense compiler run reaches register allocation with 80 internal functions among 320 retained globals. For each internal function, Lean checks that the production allocator and validator return its named LTL body. The program-level theorem joins those results in source order, including all external functions and variables, to produce `Build.denseLTL.program`. [Retained RTL](../DenseRTL.lean) · [Allocation theorem](../DenseAllocationProgram.lean)

## The 62 shared bodies

The dense and sparse harnesses link several of the same C files. Some functions declared under different names also produce identical RTL. For example, the dense `cheapautom` can use the certificate for `cheapautom_sg`. The shared module imports the sparse certificates it needs and finds candidates by comparing complete RTL bodies. For every match, Lean’s kernel proves that the named dense global contains the exact input of the reused certificate. The original allocator and validator equations then apply directly. This gives each dense function its own `rtl_eq` and exposes `regalloc_eq`, `validator_accepts`, and `transf_eq` in the same namespace. [Shared certificates](Shared.lean)

## The 16 new bodies

| Allocation rounds | Functions |
| --- | --- |
| 1 | [targetcell](Targetcell.lean), [naugraph_check](NaugraphCheck.lean), [updatecan](Updatecan.lean), [densenauty](Densenauty.lean), [naugraph:bestcell](Bestcell.lean), [naugraph_freedyn](NaugraphFreedyn.lean), [isautom](Isautom.lean), [isautom_core](IsautomCore.lean), [permset_core](PermsetCore.lean) |
| 2 | [refine](Refine.lean), [refine_core](RefineCore.lean), [refine1](Refine1.lean), [refine_trivial](RefineTrivial.lean), [main](Main.lean), [testcanlab](Testcanlab.lean) |
| 3 | [bestcell_core](BestcellCore.lean) |

Each module invokes `certify_dense_allocation` on its source global. This uses the same staged certificate checker as sparse nauty. The two largest dense bodies, `refine_core` (the body of `refine` after its allocations) and `refine1`, are split into staged certificates (`scripts/staged_allocation_modules.py`); `refine_core` runs two allocation rounds and `refine1` four. [Dense certificate command](../DenseAllocationCertificate.lean) · [Worked explanation of allocation](../SparseAllocation/README.md)

To inspect a dense certificate, import the aggregate and check its final equation.

```lean
import NautyVerified.Build.DenseAllocation

#check NautyVerified.Build.DenseAllocations.refine.transf_eq
#print axioms NautyVerified.Build.DenseAllocations.refine.transf_eq
```

To check all four public equations for each dense function, run the inventory after building the allocation proof. The last command also checks the unconditional compilation and correctness theorem.

```sh
lake build NautyVerified.Build.DenseAllocationProgram
lake env lean --run scripts/check_dense_allocation.lean
lake build NautyVerified.Statement.Final
```
