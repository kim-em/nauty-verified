import NautyVerified.Statement.Compose
import NautyVerified.Source.Sparse
import NautyVerified.Statement.SparseExpected

/-!
# The sparse harness: input, output and the binary

The verified sparse program is `sparse_main.c` linked with nauty's sparse
sources (`Source.sparse`). It talks to its environment as `dense_main.c` does,
through `nv_read` and `nv_write` under the same environment `xi`, so
`reads`, `writes` and `Consistent` (`Statement/Harness.lean`) apply unchanged.
This module fixes

* `sparseInput G`: the numbers `sparse_main` reads for the coloured sparse
  graph `G`: `n`, the colour of each vertex, the degree of each vertex, then
  each vertex's neighbours in the order `G` stores them;
* `expectedSparse G`: the numbers it writes when nauty computes what
  HexGraphIso's sparse search computes on `G`;
* `SparseCompiled tp`: `tp` is the binary CompCert4Lean compiles from the
  linked sparse program, and `sparse_backward`, Phase 3's backward simulation
  for it.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Smallstep
open Hex.GraphIso

/-! ## The binary -/

/-- The binary compiled from the linked sparse program. -/
abbrev SparseCompiled (tp : X86.Asm.program) : Prop :=
  Build.compile Source.sparse.fresh Source.sparse.program = .ok tp

/-- Every behaviour of the compiled sparse binary is an improvement of a
behaviour of `sparse.locals`, as `dense_backward` for the dense program. -/
theorem sparse_backward (tp : X86.Asm.program) (hc : SparseCompiled tp)
    (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls) :
    backward_simulation (Cfrontend.Clight.semantics2 xi Source.sparse.locals)
      (X86.Asm.semantics Build.config xi tp) := by
  have hcomp : Driver.Compiler.transf_c_program Build.config (Prototype.selectionFor Build.config)
      Build.inlining (Allocator.regalloc Build.config .empty) Prototype.enumeration
      (Source.freshContext Source.sparse.fresh) Source.sparse.program = .OK tp := by
    have hc : Build.compile Source.sparse.fresh Source.sparse.program = .ok tp := hc
    unfold Build.compile at hc
    split at hc
    · cases hc; assumption
    · cases hc
  have hlocals := Source.sparse.locals_eq Build.config.options Build.config.x86_64ABI
    Build.config.relocation
  exact Driver.Compiler.transf_c_program_clight_correct Build.config _ _ _ _ _ xi _ _ _ tp hcomp
    Source.sparse.clight_eq hlocals

end NautyVerified.Statement
