import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Proofs.IsautomCore.Model

/-!
# `isautom_core` as a footprint call

`spec` is the `Footprint.Spec` of `long isautom_core(graph *g, int *perm, int digraph, int m,
int n)`: no struct fields (the arguments are indexed directly: `0 g`, `1 perm`, `2 digraph`,
`3 m`, `4 n`), the two regions it reads (`IsautomCore.encode` lists them) and the computation
`IsautomCore.onBytes`. Its external semantics is `Footprint.Sem spec`, and the assembly
replacement is proved against it.

`Cert` is what each call of the C function in the verified Clight run certifies
(`Logic.recordedFunctions`), as `RefineCells.Cert`.
-/

namespace NautyVerified.IsautomCore

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word
open NautyVerified.RefineCells (len byteNat natByte)

/-- `long isautom_core(graph *, int *, int, int, int)`. -/
def sg : signature := ⟨[.Xptr, .Xptr, .Xint, .Xint, .Xint], .Xlong, cc_default⟩

/-- The regions, in the order of `IsautomCore.encode`: the graph (argument 0, `8mn` bytes,
wide: each word may hold a `long`'s fragments) and `perm` (argument 1, `4n` bytes), both
read only. -/
def regions (vs : List val) : List Region :=
  let m := len vs[3]?
  let n := len vs[4]?
  [⟨0, 8 * m * n, false, 0, true⟩, ⟨1, 4 * n, false, 0, false⟩]

/-- The computation on the viewed arguments and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[2]?, vs[3]?, vs[4]? with
  | some (val.Vint digraph), some (val.Vint m), some (val.Vint n) =>
    (onBytes (intOfZ (Int.signed digraph)) (intOfZ (Int.signed m)) (intOfZ (Int.signed n))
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

/-- `isautom_core` as a footprint call. -/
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

end NautyVerified.IsautomCore
