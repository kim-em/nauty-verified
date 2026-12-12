import NautyVerified.Build.SparseRTL
import NautyVerified.Build.AllocationCertificateData

namespace NautyVerified.Build.sparseLTL

open Lean Elab Command CompCert4Lean Backend Common.AST

instance : ToExpr LTL.fundef := inferInstanceAs (ToExpr (fundef LTL.function))

-- Save the proposed output one global at a time so later passes can use the
-- concrete LTL without evaluating register allocation again.
run_cmd
  let .OK p := Allocation.transf_program config (Allocator.regalloc config .empty) sparseRTL.live
    | throwError "register allocation failed on the retained sparse RTL program"
  Source.emitDefs (← getCurrNamespace) `global `defs (Source.nameLookup Source.sparse.names) p.prog_defs

def program : LTL.program := ⟨defs, sparseRTL.live.prog_public, sparseRTL.live.prog_main⟩

end NautyVerified.Build.sparseLTL
