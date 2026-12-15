import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Proofs.CheapautomLeaf.Model

/-!
# `cheapautom` as a footprint call

`spec` is the `Footprint.Spec` of `boolean cheapautom(int *ptn, int level, boolean digraph,
int n)` (`boolean` is `int`), dense `cheapautom` and sparse `cheapautom_sg` alike: no struct
fields (the arguments are indexed directly: `0 ptn`, `1 level`, `2 digraph`, `3 n`), one region
read when `n > 0` (`ptn`, `4n` bytes) and none otherwise, and the computation
`CheapautomLeaf.onBytes`. The result is an `int`. Its external semantics is
`Footprint.Sem spec`, and the assembly replacement is proved against it.

`Cert` is what each call of the C function in the verified Clight run certifies
(`Logic.recordedFunctions`), as `IsautomCore.Cert`.
-/

namespace NautyVerified.CheapautomLeaf

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word
open NautyVerified.RefineCells (len byteNat natByte)

/-- `int cheapautom(int *, int, int, int)`. -/
def sg : signature := ⟨[.Xptr, .Xint, .Xint, .Xint], .Xint, cc_default⟩

/-- The regions: `ptn` (argument 0, `4n` bytes, read only) when `n > 0`, else none. -/
def regions (vs : List val) : List Region :=
  let n := len vs[3]?
  if n = 0 then [] else [⟨0, 4 * n, false, 0, false⟩]

/-- The computation on the viewed arguments and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[1]?, vs[2]?, vs[3]? with
  | some (val.Vint level), some (val.Vint digraph), some (val.Vint n) =>
    (onBytes (intOfZ (Int.signed level)) (intOfZ (Int.signed digraph)) (intOfZ (Int.signed n))
        (ins.map (·.map byteNat))).map
      fun (r, outs) => (.Vint (ir r), outs.map (·.map natByte))
  | _, _, _ => none

theorem callRun_int {vs ins res outs} (h : callRun vs ins = some (res, outs)) : ∃ n, res = .Vint n := by
  unfold callRun at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- `cheapautom` as a footprint call. -/
def spec : Spec where
  sg := sg
  regions := regions
  run := callRun
  scalar h := .inl (callRun_int h)
  typed h := by obtain ⟨_, rfl⟩ := callRun_int h; trivial

/-- What a call of the C function certifies: the footprint call's semantics yields the
same result from the same entry memory, in a memory with the same contents as the C
function's exit memory (`SameContents.Same`). -/
def Cert (ge : CompCert4Lean.Common.Globalenvs.Senv.t) (args : List val) (m : mem) (v : val)
    (m' : mem) : Prop :=
  ∃ m'', Sem spec ge args m CompCert4Lean.Common.Events.E0 v m'' ∧
    NautyVerified.Hybrid.SameContents.Same m' m''

end NautyVerified.CheapautomLeaf
