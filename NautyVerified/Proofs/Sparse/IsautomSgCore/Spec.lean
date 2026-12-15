import NautyVerified.Proofs.Sparse.RefineSg.Spec
import NautyVerified.Proofs.Sparse.IsautomSgCore.Model

/-!
# `isautom_sg_core` as a footprint call

`spec` is the `Footprint.Spec` of `long isautom_sg_core(struct nv_iasg *a)`: the struct
fields it loads, the six regions (`IsautomSgCore.encode` lists them) and the computation
`IsautomSgCore.onBytes`. Its external semantics is `Footprint.Sem spec`, and the assembly
replacement (`asm/isautom_sg_core.S`) is proved against it.

The struct's `val` (offset 56) is read and written, so it is a region of the struct
argument, apart from the loaded fields (`0..55` and `elen` at 64).

`Cert` is what each call of the C function in the verified Clight run certifies, as
`BestcellSgCore.Cert`.
-/

namespace NautyVerified.Sparse.IsautomSgCore

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word
open NautyVerified.Sparse.RefineSg (len byteNat natByte)

/-- `long isautom_sg_core(struct nv_iasg *)`. -/
def sg : signature := ⟨[.Xptr], .Xlong, cc_default⟩

/-- `struct nv_iasg`: `v 0, d 8, e 16, p 24, mark 32` (pointers), `marksz 40` (`size_t`),
`digraph 48, n 52` (`int`), `val 56` (`int`, a region), `elen 64` (`size_t`); size 72. The
loaded values follow the argument: indices 1 to 5 are the pointers, 6 `marksz`, 7
`digraph`, 8 `n`, 9 `elen`. -/
def fields : List (Nat × Nat × memory_chunk) :=
  [(0, 0, .Mint64), (0, 8, .Mint64), (0, 16, .Mint64), (0, 24, .Mint64), (0, 32, .Mint64),
   (0, 40, .Mint64), (0, 48, .Mint32), (0, 52, .Mint32), (0, 64, .Mint64)]

/-- The regions, in the order of `IsautomSgCore.encode`. `v` (`size_t`) is wide, as in
`BestcellSgCore.regions`. `e` has `elen` entries (the caller's `nde`, or `1` with
`nv_sg_e0` when the graph has no edges). `mark` (`2 marksz` bytes) and `val` (the struct's
4 bytes at 56) are written. -/
def regions (vs : List val) : List Region :=
  let marksz := len vs[6]?
  let n := len vs[8]?
  let elen := len vs[9]?
  [⟨1, 8 * n, false, 0, true⟩, ⟨2, 4 * n, false, 0, false⟩, ⟨3, 4 * elen, false, 0, false⟩,
   ⟨4, 4 * n, false, 0, false⟩, ⟨5, 2 * marksz, true, 0, false⟩, ⟨0, 4, true, 56, false⟩]

/-- The computation on the viewed arguments and fields and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[6]?, vs[7]?, vs[8]?, vs[9]? with
  | some (val.Vlong ms), some (val.Vint dg), some (val.Vint n), some (val.Vlong el) =>
    (onBytes (intOfZ (Int64.signed ms)) (intOfZ (Int.signed dg)) (intOfZ (Int.signed n))
        (intOfZ (Int64.signed el)) (ins.map (·.map byteNat))).map
      fun (r, outs) => (.Vlong (lr r), outs.map (·.map natByte))
  | _, _, _, _ => none

theorem callRun_long {vs ins res outs} (h : callRun vs ins = some (res, outs)) : ∃ n, res = .Vlong n := by
  unfold callRun at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- `isautom_sg_core` as a footprint call. -/
def spec : Spec where
  sg := sg
  fields := fields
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

end NautyVerified.Sparse.IsautomSgCore
