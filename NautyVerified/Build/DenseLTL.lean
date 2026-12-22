import NautyVerified.Build.AllocationCertificateData
import NautyVerified.Build.DenseRTL

/-! The native allocation proposal for the dense harness. -/

namespace NautyVerified.Build.denseLTL

open Lean Elab Command CompCert4Lean Backend Common.AST

local instance : ToExpr LTL.fundef := inferInstanceAs (ToExpr (fundef LTL.function))

-- Save the proposed output one global at a time so later passes can use the
-- concrete LTL without evaluating register allocation again.
run_cmd
  let .OK p := Allocation.transf_program false config (Allocator.regalloc config .empty) denseRTL.live
    | throwError "register allocation failed on the retained dense RTL program"
  Source.emitDefs (← getCurrNamespace) `global `defs (Source.nameLookup Source.dense.names) p.prog_defs

def program : LTL.program := ⟨defs, denseRTL.live.prog_public, denseRTL.live.prog_main⟩

end NautyVerified.Build.denseLTL
