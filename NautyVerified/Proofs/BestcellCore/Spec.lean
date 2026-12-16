import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Proofs.BestcellCore.Model

/-!
# `bestcell_core` as a footprint call

`spec` is the `Footprint.Spec` of `long bestcell_core(struct nv_bc *a)`: the struct fields it
loads, the six regions it reads (`BestcellCore.encode` lists them) and the computation
`BestcellCore.onBytesZ` (`onBytes` after zeroing `workperm[0..n)` and `bucket[0..n)`, which
`bestcell_core` does first). Its external semantics is `Footprint.Sem spec`, and the assembly
replacement is proved against it.

`Cert` is what each call of the C function in the verified Clight run certifies
(`Logic.recordedFunctions`), as `RefineCells.Cert`.
-/

namespace NautyVerified.BestcellCore

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word
open NautyVerified.RefineCells (len byteNat natByte)

/-- `long bestcell_core(struct nv_bc *)`. -/
def sg : signature := ⟨[.Xptr], .Xlong, cc_default⟩

/-- `struct nv_bc`: `g 0, lab 8, ptn 16, workperm 24, workset 32, bucket 40` (pointers),
`level 48, m 52, n 56` (`int`); size 64. The loaded values follow the argument: indices 1 to
6 are the pointers, 7 to 9 the `int` fields. -/
def fields : List (Nat × Nat × memory_chunk) :=
  [(0, 0, .Mint64), (0, 8, .Mint64), (0, 16, .Mint64), (0, 24, .Mint64), (0, 32, .Mint64),
   (0, 40, .Mint64), (0, 48, .Mint32), (0, 52, .Mint32), (0, 56, .Mint32)]

/-- The regions, in the order of `BestcellCore.encode`. The `set` arrays (the graph and
`workset`) are wide: each word may hold a `long`'s fragments. `bucket` is its first `4n`
bytes (its block is longer). -/
def regions (vs : List val) : List Region :=
  let m := len vs[8]?
  let n := len vs[9]?
  [⟨1, 8 * m * n, false, 0, true⟩, ⟨2, 4 * n, false, 0, false⟩, ⟨3, 4 * n, false, 0, false⟩,
   ⟨4, 4 * n, true, 0, false⟩, ⟨5, 8 * m, true, 0, true⟩, ⟨6, 4 * n, true, 0, false⟩]

/-- The computation on the viewed arguments and fields and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[7]?, vs[8]?, vs[9]? with
  | some (val.Vint level), some (val.Vint m), some (val.Vint n) =>
    (onBytesZ (intOfZ (Int.signed level)) (intOfZ (Int.signed m)) (intOfZ (Int.signed n))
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

/-- `bestcell_core` as a footprint call. -/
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

end NautyVerified.BestcellCore
