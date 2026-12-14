import NautyVerified.Logic.Call
import NautyVerified.Proofs.RefineCells.Spec

/-!
# The specification of the C function `refine_cells`

`funSpec`: called with the address of a struct (offset 0) whose fields and
regions satisfy the premises of the footprint semantics `Footprint.Sem spec`,
with the nine argument regions in distinct blocks apart from the struct's (`posp` lies in
`bucket`'s block after `bucket`'s bytes: `RegionsOk` keeps both below `2^64`), each
region aligned for its element type and below `2^64`, and the written regions
writable, the C function returns silently and certifies the call (`Cert`): the
post is the certificate `Logic.recordedFunctions` asks for.
-/

namespace NautyVerified.RefineCells

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Events
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Logic

/-- The element alignment of each region, in the order of `regions`. -/
def aligns : List Nat := [8, 4, 4, 4, 4, 8, 8, 4, 4, 4, 4]

/-- Each region is aligned, ends below `2^64`, and is writable if written. -/
def RegionsOk (m : mem) (locs : List Loc) : Prop :=
  ∀ i (l : Loc), locs[i]? = some l →
    (aligns.getD i 1 : Int) ∣ intOfZ (Ptrofs.unsigned l.ofs) ∧
    intOfZ (Ptrofs.unsigned l.ofs) + l.len < 2 ^ 64 ∧
    (l.writes = true → Mem.range_perm m l.b (Ptrofs.unsigned l.ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) Cur Writable)

/-- The precondition: the premises of `Sem spec` on the struct pointer, distinct
blocks, and `RegionsOk`. -/
def Pre (args : List val) (m : mem) : Prop :=
  ∃ b ptrs locs ins res outs,
    args = [.Vptr b Ptrofs.zero] ∧
    loadFields m args spec.fields = some ptrs ∧
    locate (args ++ ptrs) (spec.regions ((args ++ ptrs).map view)) = some locs ∧
    (b :: (locs.take 9).map Loc.b).Pairwise (· ≠ ·) ∧
    readAll m locs = some ins ∧
    spec.run ((args ++ ptrs).map view) ins = some (res, outs) ∧
    RegionsOk m locs

/-- `Pre` for a struct at any offset `o` of its block whose 112 bytes do not wrap. -/
def PreAt (args : List val) (m : mem) : Prop :=
  ∃ b o ptrs locs ins res outs,
    args = [.Vptr b o] ∧ intOfZ (Ptrofs.unsigned o) + 112 < 2 ^ 64 ∧
    loadFields m args spec.fields = some ptrs ∧
    locate (args ++ ptrs) (spec.regions ((args ++ ptrs).map view)) = some locs ∧
    (b :: (locs.take 9).map Loc.b).Pairwise (· ≠ ·) ∧
    readAll m locs = some ins ∧
    spec.run ((args ++ ptrs).map view) ins = some (res, outs) ∧
    RegionsOk m locs

theorem pre_at {args : List val} {m : mem} (h : Pre args m) : PreAt args m := by
  obtain ⟨b, ptrs, locs, ins, res, outs, h1, h2⟩ := h
  exact ⟨b, Ptrofs.zero, ptrs, locs, ins, res, outs, h1, by decide, h2⟩

/-- `refine_cells`'s specification in the global environment `ge`. -/
def funSpec (ge : genv) : FunSpec where
  pre := Pre
  post args m t v m' := t = E0 ∧ Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m'

/-- `funSpec` for a struct at any offset (`PreAt`). -/
def funSpecAt (ge : genv) : FunSpec where
  pre := PreAt
  post := (funSpec ge).post

end NautyVerified.RefineCells
