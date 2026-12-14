import NautyVerified.Proofs.Sparse.Refine.Blocks
import NautyVerified.Logic.Array

/-!
# The globals `bestcell_sg` passes to `bestcell_sg_core`

`BcPerm m`: the 88 bytes of `nv_bcsg_arg`, the argument struct of `bestcell_sg_core`, are
writable. `E0Int m`: `nv_sg_e0`, the one-`int` `e` passed for a graph without edges, holds an
`int` (`Refine.SgE0`, stated here below the refine proofs).
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified NautyVerified.Logic

/-- `nv_bcsg_arg`'s 88 bytes are writable. -/
def BcPerm (m : mem) : Prop :=
  Mem.range_perm m Refine.Block.nvBcsgArg (zOfInt 0) (zOfInt 88) .Cur .Writable

/-- `nv_sg_e0` holds an `int`. -/
def E0Int (m : mem) : Prop := ∃ x, ArrayAt m .Mint32 Refine.Block.nvSgE0 0 (fun _ => .Vint x) 1

end NautyVerified.Proofs.Sparse.Bestcell
