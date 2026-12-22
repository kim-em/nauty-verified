import NautyVerified.Build.PostAllocationReification
import NautyVerified.Build.DenseLTL

/-! Concrete proposals for the dense backend's LTL-to-Linear passes. -/

namespace NautyVerified.Build

open Lean Elab Command CompCert4Lean Backend Common.AST

namespace denseLTL

local instance : ToExpr LTL.fundef := inferInstanceAs (ToExpr (fundef LTL.function))

run_cmd
  let p := Tunneling.tunnel_program program
  Source.emitDefs ((← getCurrNamespace) ++ `tunneled) `global `defs
    (Source.nameLookup Source.dense.names) p.prog_defs

def tunneled : LTL.program :=
  ⟨tunneled.defs, denseLTL.program.prog_public, denseLTL.program.prog_main⟩

end denseLTL

namespace denseLinear

run_cmd
  let .OK p := Linearize.transf_program false Prototype.enumeration denseLTL.tunneled
    | throwError "linearization failed on the dense LTL program"
  let base ← getCurrNamespace
  let nameOf := Source.nameLookup Source.dense.names
  Source.emitDefs (base ++ `linearized) `global `defs nameOf p.prog_defs
  Source.emitDefs (base ++ `cleaned) `global `defs nameOf
    (CleanupLabels.transf_program p).prog_defs

def linearized : Linear.program :=
  ⟨linearized.defs, denseLTL.tunneled.prog_public, denseLTL.tunneled.prog_main⟩

def cleaned : Linear.program := ⟨cleaned.defs, linearized.prog_public, linearized.prog_main⟩

end denseLinear

end NautyVerified.Build
