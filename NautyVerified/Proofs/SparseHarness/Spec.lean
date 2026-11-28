import NautyVerified.Proofs.Sparsenauty.Spec
import NautyVerified.Statement.Sparse

/-!
# `sparse_main`'s specification

`sparseMainSpec G ins`: from the sparse program's initial memory, `main`
returns 0 with a trace that reads `ins`, writes `Statement.expectedSparse G`
and reads 0 from every volatile location, as `mainSpec` for the dense
harness.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values
open NautyVerified NautyVerified.Logic NautyVerified.Word
open Hex.GraphIso

/-- `main` from the sparse program's initial memory. -/
def sparseMainSpec {n k : Nat} (G : Sparse.Colored n k) (ins : List Int) : FunSpec where
  pre args m := args = [] ∧ Genv.init_mem Top.sparseProg = some m
  post _ _ t v _ := v = .Vint (ir 0) ∧ Statement.reads t = ins.map some ∧
    Statement.writes t = Statement.expectedSparse G ∧ Statement.VloadsZero t

open NautyVerified.Proofs.Dispatch (Arrs) in
open CompCert4Lean.Common.Memory CompCert4Lean.Foundation.Numbers.Rocq.Coq in
/-- `sparsenautySpec`, also keeping `sparse_main`'s two `sparsegraph` locals,
`sg` at `bg` and `canong` at `bc`, freeable: `main`'s `return` frees them. -/
def sparsenautySpecF {n k : Nat} (G : Sparse.Colored n k) (gens : List (Array Nat)) (gl : Arrs)
    (bg bl bp bo bst bc : block) : FunSpec where
  pre args m := (Sparsenauty.sparsenautySpec G gens gl bg bl bp bo bst bc).pre args m ∧
    Mem.range_perm m bg (zOfInt 0) (zOfInt 80) .Cur .Freeable ∧
    Mem.range_perm m bc (zOfInt 0) (zOfInt 80) .Cur .Freeable
  post args m t v m' := (Sparsenauty.sparsenautySpec G gens gl bg bl bp bo bst bc).post args m t v m' ∧
    Mem.range_perm m' bg (zOfInt 0) (zOfInt 80) .Cur .Freeable ∧
    Mem.range_perm m' bc (zOfInt 0) (zOfInt 80) .Cur .Freeable

end NautyVerified.Proofs.SparseHarness
