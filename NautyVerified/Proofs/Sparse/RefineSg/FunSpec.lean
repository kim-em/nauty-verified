import NautyVerified.Logic.Call
import NautyVerified.Proofs.Sparse.RefineSg.Spec

/-!
# The specification of the C function `refine_sg_pure`

`funSpec`: called with the address of a struct (offset 0) whose fields and regions
satisfy the premises of the footprint semantics `Footprint.Sem spec`, with the twelve
array regions in distinct blocks apart from the struct's, each region aligned for its
element type and below `2^64`, and the written regions writable, the C function returns
silently and certifies the call (`Cert`). This is `RefineCells.funSpec` for
`RefineSg.spec`.

`funSpecB` adds `WrittenBytes`, the premise `RefineCells.funSpecB` adds: the written
regions hold plain bytes on entry. The spec allows `long` fragments in the wide `active`,
which the C leaves in the words it does not store to, so its exit memory could not have
the bytes `writeAll` stores there. The C proof (`C/Satisfies.lean`,
`refineSgPure_satisfies`) is of `funSpecB`.
-/

namespace NautyVerified.Sparse.RefineSg

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Events
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Logic

/-- The element alignment of each region, in the order of `regions`: `lab ptn` (`int`),
`active v` (8 bytes), `d e cst act hits hcl` (`int`), `vm1 vm2` (`short`) and the
struct's tail (`int`s, then `bm`'s `long`s at offset 480). -/
def aligns : List Nat := [4, 4, 8, 8, 4, 4, 4, 4, 4, 4, 2, 2, 4]

/-- Each region is aligned, ends below `2^64`, and is writable if written. -/
def RegionsOk (m : mem) (locs : List Loc) : Prop :=
  ∀ i (l : Loc), locs[i]? = some l →
    (aligns.getD i 1 : Int) ∣ intOfZ (Ptrofs.unsigned l.ofs) ∧
    intOfZ (Ptrofs.unsigned l.ofs) + l.len < 2 ^ 64 ∧
    (l.writes = true → Mem.range_perm m l.b (Ptrofs.unsigned l.ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) Cur Writable)

/-- The precondition: the premises of `Sem spec` on the struct pointer, the twelve array
regions in distinct blocks apart from the struct's, and `RegionsOk`. -/
def Pre (args : List val) (m : mem) : Prop :=
  ∃ b ptrs locs ins res outs,
    args = [.Vptr b Ptrofs.zero] ∧
    loadFields m args spec.fields = some ptrs ∧
    locate (args ++ ptrs) (spec.regions ((args ++ ptrs).map view)) = some locs ∧
    (b :: (locs.take 12).map Loc.b).Pairwise (· ≠ ·) ∧
    readAll m locs = some ins ∧
    spec.run ((args ++ ptrs).map view) ins = some (res, outs) ∧
    RegionsOk m locs

/-- `refine_sg_pure`'s specification in the global environment `ge`. -/
def funSpec (ge : genv) : FunSpec where
  pre := Pre
  post args m t v m' := t = E0 ∧ Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m'

/-- Every written region holds plain bytes (no `long` fragments). -/
def WrittenBytes (args : List val) (m : mem) : Prop :=
  ∀ ptrs locs, loadFields m args spec.fields = some ptrs →
    locate (args ++ ptrs) (spec.regions ((args ++ ptrs).map view)) = some locs →
    ∀ l ∈ locs, l.writes = true → ∃ ys : List byte,
      Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) = some (ys.map .Byte)

/-- `funSpec` with the written regions holding plain bytes on entry. -/
def funSpecB (ge : genv) : FunSpec where
  pre args m := Pre args m ∧ WrittenBytes args m
  post := (funSpec ge).post

end NautyVerified.Sparse.RefineSg
