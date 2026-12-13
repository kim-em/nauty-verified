import NautyVerified.Proofs.Sparsenauty.Spec
import NautyVerified.Statement.Sparse
import NautyVerified.Proofs.IO.Token

/-!
# `sparse_main`'s specification

`sparseMainSpec G ins W`: from the sparse program's initial memory, `main`
returns 0 with a trace that reads `ins` through the segments `W 0, W 1, ...`
of the input, writes `Statement.expectedSparse G`
and reads 0 from every volatile location, as `mainSpec` for the dense
harness.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values
open NautyVerified NautyVerified.Logic NautyVerified.Word
open Hex.GraphIso

/-- `main` from the sparse program's initial memory. -/
def sparseMainSpec {n k : Nat} (G : Sparse.Colored n k) (ins : List Int) (W : Nat → List Int) :
    FunSpec where
  pre args m := args = [] ∧ Genv.init_mem Top.sparseProg = some m
  post _ _ t v _ := v = .Vint (ir 0) ∧ Statement.reads t = (Proofs.IO.segsAt W 0 ins.length).map some ∧
    Statement.writes t = Statement.render (Statement.expectedSparse G) ∧ Statement.VloadsZero t

end NautyVerified.Proofs.SparseHarness
