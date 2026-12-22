import VersoManual
import NautyVerified.Statement.Isomorphism
import NautyVerified.Statement.SparseFinal
import NautyVerified.Build.SparseAllocation.RanInit

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The manual is rendered only as HTML, whose code blocks fit 80 columns.
set_option verso.code.warnLineLength 80

#doc (Manual) "Compiling nauty, provably" =>
%%%
tag := "compilation"
file := "compilation"
%%%

[CompCert](https://compcert.org/) is a C compiler with a proof. Its main
theorem says that if compilation of a program succeeds, every behaviour of the
assembly it produces is a behaviour allowed by the C semantics of the source.
[CompCert4Lean](https://github.com/fanlong/compcert4lean) ports CompCert's
compiler core and its proofs to Lean, with a register allocator written in
Lean and verified by CompCert's validator.

The theorem has a hypothesis: *if compilation succeeds*. A compiler pass can
fail, and register allocation in particular can give up. Until that
hypothesis is discharged, everything downstream is conditional on an unproved
fact about one specific compiler run. This chapter discharges it. Lean
proves, with no hypotheses, that compiling nauty succeeds, and names the
x86-64 program that comes out:

```lean
open NautyVerified

example :
    Build.compile Source.dense.fresh Source.dense.program =
      .ok Build.denseAsm.program :=
  Build.dense_compile_eq

example :
    Build.compile Source.sparse.fresh Source.sparse.program =
      .ok Build.sparseAsm.program :=
  Build.sparse_compile_eq
```

Each equation is about one concrete program and one concrete compiler, so no
general theorem can supply it. The proof has to *run* the compiler inside
Lean's kernel, or check a certificate of what the run did.

# What goes in

The input is the unmodified source of nauty 2.9.3. For dense nauty this is
`nauty.c`, `nautil.c`, `naugraph.c`, `schreier.c` and `naurng.c`, checked
against their published checksums. They are linked with a small harness,
`dense_main.c`. It reads a coloured graph, calls `densenauty` with the options
`HexGraphIso` pins (canonical labelling on, caller-supplied partition), and
writes out everything nauty returns. Sparse nauty uses `nausparse.c` in place
of `naugraph.c` and `sparse_main.c` as its harness. One build configuration
is shared by every build: 64-bit setwords, and nauty's portable bit-counting
tables instead of compiler intrinsics.

nauty needs one accommodation. It reads `firstcode[0]` without ever writing
it (`nauty.c:884`), which C, and hence CompCert's semantics, treats as
undefined behaviour. Every allocation therefore goes through a zero-filling
`malloc`, and nauty's sources stay byte-for-byte unmodified.

CompCert's own frontend (preprocessor, parser and elaborator) turns each
translation unit into typed `Csyntax`. The result is exported as JSON and
committed. A Lean command, `c_unit`, decodes each file with the compiler
driver's own decoder and adds it as a closed Lean term. A second command,
`c_link`, renames identifiers the way a system linker would and links the
units with CompCert's `Ctypes.link_program`. That gives one whole-program
`Csyntax` term per harness, {name NautyVerified.Source.dense.program}`Source.dense.program`
and {name NautyVerified.Source.sparse.program}`Source.sparse.program`.

# The passes

From `Csyntax` the compiler runs CompCert's sequence of passes:

* `SimplExpr` and `SimplLocals` produce Clight, a C subset with side-effect-free
  expressions. The program logic in the {ref "refinement"}[next chapter]
  works at this level;
* `Cshmgen`, `Cminorgen` and `Selection` lower to Cminor and CminorSel, which
  have explicit memory operations and x86-64 instruction selection;
* `RTLgen` builds RTL, a control-flow graph over unboundedly many virtual
  registers, which `Inlining`, `Renumber` and `Unusedglob` then simplify;
* `Allocation` assigns every virtual register a machine register or stack
  slot, producing LTL;
* `Tunneling`, `Linearize`, `CleanupLabels`, `Stacking` and `Asmgen` lay
  out the code, build the stack frames and emit x86-64 assembly.

The proof follows the same sequence. After each pass the output is added to
the Lean environment as one definition per global. A kernel-checked equation
connects each pass's input to its output, and the equations are chained
together. Most passes are proved by plain evaluation in the kernel, with
proof term `Eq.refl`. Passes defined by well-founded recursion are first
rewritten to an equal definition that the kernel can unfold. Nothing in this
process trusts the elaborator, the interpreter, or the native code that
proposed the outputs. Only the kernel's acceptance of each equation counts.

# Register allocation

Register allocation is where evaluation alone stops being practical. The
allocator is graph-colouring register allocation with iterated register
coalescing. It builds an *interference graph*, whose vertices are virtual
registers and whose edges join registers that are live at the same time.
It then colours that graph with machine registers. When there are not enough
colours, it marks some registers to *spill* to the stack, inserts the stores
and reloads, and runs again. After allocation, CompCert's validator checks the
RTL input and LTL output together.

The allocation pass visits every function in the retained program, so every
function needs its own result. Sparse nauty has 91 internal functions at this
stage, and dense nauty has 73. For each one, Lean proves four equations: the
retained RTL body is the expected one, the allocator returns a particular LTL
body, the validator accepts the pair, and the full per-function pass
succeeds with that body. Most functions need a single line:

```
certify_sparse_allocation ran_init
```

The command runs the allocator natively to find out what it does. It records
how many rounds the allocator takes, the intermediate states, and the
liveness, interference and colouring tables. It then generates
kernel-checked proofs for each stage and joins the stages with a small
tactic built on `vcgen` and `grind`. That combination handles almost all of
the bookkeeping: matching each stage's output to the next stage's input and
showing which branch each round takes. For example:

```lean
open NautyVerified.Build SparseAllocations CompCert4Lean Backend in
example : Allocation.transf_function false config (Allocator.regalloc config .empty)
    ran_init.rtl = .OK ran_init.allocated :=
  ran_init.transf_eq
```

Here `ran_init` is the C function `ran_init(seed)`, whose body is the call
`ran_init_2(seed, 0)`. Its RTL has three instructions, and the allocator puts
the zero straight into `RSI`, the second argument register. The largest function, sparse `refine_sg`, has
1,339 RTL instructions. On the first round the allocator chooses to spill 16
temporaries, and it succeeds on the second. Those two rounds account for
14,685 of the 33,887 coalescing steps in the whole sparse program, and its
certificate is built in separate stages.

Of the sparse functions, 65 finish in one round, 22 in two, two in three and
two in four. The two four-round functions are instantiations of the same
sorting template in different files. Lean checks that their RTL is identical
and they share one certificate. The dense program reuses 62 sparse
certificates in the same way: Lean proves that the dense function has exactly
the RTL of a certified sparse one. The other 11 dense functions have their
own certificates.

The whole-program result places each function's equation at its position in
the list of retained globals, carries the external functions and variables
through, and finishes the remaining passes, giving
{name NautyVerified.Build.dense_compile_eq}`dense_compile_eq` and
{name NautyVerified.Build.sparse_compile_eq}`sparse_compile_eq`.
The [allocation README](https://github.com/kim-em/nauty-verified/blob/main/NautyVerified/Build/SparseAllocation/README.md)
and the [technical guide](https://github.com/kim-em/nauty-verified/blob/main/docs/sparse-allocation.md)
go into more detail.
