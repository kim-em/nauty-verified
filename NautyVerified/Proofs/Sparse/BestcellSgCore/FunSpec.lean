import NautyVerified.Logic.Call
import NautyVerified.Proofs.RefineCells.FunSpec
import NautyVerified.Proofs.Sparse.BestcellSgCore.Spec

/-!
# The specification of the C function `bestcell_sg_core`

`funSpec`: called with the address of a struct (offset 0) whose fields and regions satisfy
the premises of the footprint semantics `Footprint.Sem spec`, with the nine regions in
distinct blocks apart from the struct's, each region aligned for its element type and below
`2^64`, and the written regions writable, the C function returns silently and certifies the
call (`Cert`), as `RefineCells.funSpec`. No written region is wide, so no `WrittenBytes`
premise (as `RefineSg.funSpecB`'s) is needed.
-/

namespace NautyVerified.Sparse.BestcellSgCore

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Events
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Logic

/-- The element alignment of each region, in the order of `regions`: `v` (8 bytes), then
the `int` arrays. -/
def aligns : List Nat := [8, 4, 4, 4, 4, 4, 4, 4, 4]

/-- Each region is aligned, ends below `2^64`, and is writable if written. -/
def RegionsOk (m : mem) (locs : List Loc) : Prop :=
  ∀ i (l : Loc), locs[i]? = some l →
    (aligns.getD i 1 : Int) ∣ intOfZ (Ptrofs.unsigned l.ofs) ∧
    intOfZ (Ptrofs.unsigned l.ofs) + l.len < 2 ^ 64 ∧
    (l.writes = true → Mem.range_perm m l.b (Ptrofs.unsigned l.ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) Cur Writable)

/-- The precondition: the premises of `Sem spec` on the struct pointer, distinct blocks,
and `RegionsOk`. -/
def Pre (args : List val) (m : mem) : Prop :=
  ∃ b ptrs locs ins res outs,
    args = [.Vptr b Ptrofs.zero] ∧
    loadFields m args spec.fields = some ptrs ∧
    locate (args ++ ptrs) (spec.regions ((args ++ ptrs).map view)) = some locs ∧
    (b :: locs.map Loc.b).Pairwise (· ≠ ·) ∧
    readAll m locs = some ins ∧
    spec.run ((args ++ ptrs).map view) ins = some (res, outs) ∧
    RegionsOk m locs

/-- `bestcell_sg_core`'s specification in the global environment `ge`. -/
def funSpec (ge : genv) : FunSpec where
  pre := Pre
  post args m t v m' := t = E0 ∧ Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m'

end NautyVerified.Sparse.BestcellSgCore
