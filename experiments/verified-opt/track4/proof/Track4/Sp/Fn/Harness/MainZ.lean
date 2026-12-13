import Track4.Sp.Fn.Harness.MainX

/-!
# The sparse `main` (chunk 0): `sparse_main_spec : MainContract`

`main_of_fin` (the prologue, the allocations, the colour/degree/edge loops, `lab`/`ptn`, the
`sparsenauty` call; `MainY.lean`) with `fin_all` (the output and the epilogue after
`sparsenauty` returns; `MainX.lean`). Its only premise is `sparsenauty`'s contract at every
argument.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.SparseDispatch (SgLoc)

/-- **The sparse `main`'s contract**, from `sparsenauty`'s contract alone. -/
theorem sparse_main_spec
    (hSN : ∀ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
      (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64),
      SparsenautyC G sg L pl pp po sb pc outf O R ra) :
    MainContract :=
  main_of_fin hSN fin_all

end Track4.Sp.Fn.Harness.Main
