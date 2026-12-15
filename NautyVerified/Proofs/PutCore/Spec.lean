import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Proofs.PutCore.Model

/-!
# `nv_put_core` as a footprint call

`spec` is the `Footprint.Spec` of `long nv_put_core(int *a, long n, long j, long pos,
unsigned char *buf)`: no struct fields (the arguments are indexed directly: `0 a`, `1 n`,
`2 j`, `3 pos`, `4 buf`), the two regions (`PutCore.encode` lists them) and the computation
`PutCore.onBytes`. Its external semantics is `Footprint.Sem spec`, and the assembly
replacement is proved against it. `Sem` requires the regions to be disjoint.

`Cert` is what each call of the C function in the verified Clight run certifies, as
`PermsetCore.Cert`.
-/

namespace NautyVerified.PutCore

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word
open NautyVerified.RefineCells (byteNat natByte)

/-- `long nv_put_core(int *, long, long, long, unsigned char *)`. -/
def sg : signature := ⟨[.Xptr, .Xlong, .Xlong, .Xlong, .Xptr], .Xlong, cc_default⟩

/-- A non-negative `long` argument as a length. -/
def lenL : Option val → Nat
  | some (.Vlong i) => (intOfZ (Int64.signed i)).toNat
  | _ => 0

/-- The regions, in the order of `PutCore.encode`: `a` (argument 0, `4n` bytes, read) and
`buf` (argument 4, `NV_CAP` bytes, written). Both hold plain bytes. -/
def regions (vs : List val) : List Region :=
  [⟨0, 4 * lenL vs[1]?, false, 0, false⟩, ⟨4, cap, true, 0, false⟩]

/-- The computation on the viewed arguments and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[1]?, vs[2]?, vs[3]? with
  | some (val.Vlong n), some (val.Vlong j), some (val.Vlong pos) =>
    (onBytes (intOfZ (Int64.signed n)) (intOfZ (Int64.signed j)) (intOfZ (Int64.signed pos))
        (ins.map (·.map byteNat))).map
      fun (r, outs) => (.Vlong (lr r), outs.map (·.map natByte))
  | _, _, _ => none

theorem callRun_long {vs ins res outs} (h : callRun vs ins = some (res, outs)) : ∃ n, res = .Vlong n := by
  unfold callRun at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- `nv_put_core` as a footprint call. -/
def spec : Spec where
  sg := sg
  regions := regions
  run := callRun
  scalar h := .inr (callRun_long h)
  typed h := by obtain ⟨_, rfl⟩ := callRun_long h; trivial

/-- What a call of the C function certifies: the footprint call's semantics yields the
same result from the same entry memory, in a memory with the same contents as the C
function's exit memory (`SameContents.Same`). -/
def Cert (ge : CompCert4Lean.Common.Globalenvs.Senv.t) (args : List val) (m : mem) (v : val)
    (m' : mem) : Prop :=
  ∃ m'', Sem spec ge args m CompCert4Lean.Common.Events.E0 v m'' ∧
    NautyVerified.Hybrid.SameContents.Same m' m''

end NautyVerified.PutCore
