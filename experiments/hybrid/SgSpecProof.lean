import SgSpec

/-!
# `CtxSpec` gives the byte-level contract `SgNative`

`sg_native_of_ctx`: from the hypotheses of `SgNative` it builds the context `E` (the
struct address, the region bases, the model's read-only inputs, the entry data) and the
model state `st` decoded from the region bytes, shows `E.Ok` and `E.Img st`, applies
`CtxSpec`, and reads the written regions back from `E.Img st'`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem sg_native_of_ctx [Kraken.WellFormedLayout sg] (h : CtxSpec) : SgNative sgProgram.toExecutable := by
  sorry

end NautyVerified.Hybrid.SgAsm
