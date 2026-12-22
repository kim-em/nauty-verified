import NautyVerified.Build.PostAllocationReification
import NautyVerified.Build.SparseLTL

/-! Concrete proposals for the sparse backend's LTL-to-Linear passes. -/

namespace NautyVerified.Build

open Lean Elab Command CompCert4Lean Backend Common.AST

namespace sparseLTL

run_cmd
  let p := Tunneling.tunnel_program program
  Source.emitDefs ((← getCurrNamespace) ++ `tunneled) `global `defs
    (Source.nameLookup Source.sparse.names) p.prog_defs

def tunneled : LTL.program :=
  ⟨tunneled.defs, sparseLTL.program.prog_public, sparseLTL.program.prog_main⟩

end sparseLTL

namespace sparseLinear

run_cmd
  let .OK p := Linearize.transf_program false Prototype.enumeration sparseLTL.tunneled
    | throwError "linearization failed on the sparse LTL program"
  let base ← getCurrNamespace
  let nameOf := Source.nameLookup Source.sparse.names
  Source.emitDefs (base ++ `linearized) `global `defs nameOf p.prog_defs
  Source.emitDefs (base ++ `cleaned) `global `defs nameOf
    (CleanupLabels.transf_program p).prog_defs

def linearized : Linear.program :=
  ⟨linearized.defs, sparseLTL.tunneled.prog_public, sparseLTL.tunneled.prog_main⟩

def cleaned : Linear.program := ⟨cleaned.defs, linearized.prog_public, linearized.prog_main⟩

end sparseLinear

end NautyVerified.Build
