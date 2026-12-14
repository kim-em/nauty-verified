import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Proofs.RefineCore.Model

/-!
# `refine_core` as a footprint call

`spec` is the `Footprint.Spec` of `int refine_core(struct nv_ref *r)`: the struct fields it
loads, the eleven regions it reads (`RefineCore.encode` lists them) and the computation
`RefineCore.onBytes`. Its external semantics is `Footprint.Sem spec`, and the assembly
replacement is proved against it.

`struct nv_ref` (size 416):

| offset | field | |
|---|---|---|
| 0 .. 72 | `g, lab, ptn, numcells, count, active, workset, bucket, workperm` | pointers, loaded |
| 72, 76, 80 | `level, m, n` | `int`, loaded |
| 84 | padding | untouched |
| 88 | `long save[16]` | scratch |
| 216 | `struct nv_cells cells` | scratch |
| 328 | `struct nv_triv triv` | scratch |

The scratch `[88, 416)` is one written region whose new contents are all zero bytes,
whatever its entry contents (which must be plain bytes, as for every region). The routine
may use it freely while it runs: the assembly keeps its caller's return address and
callee-saved registers in `save` and fills the callee structs (pointers included) before
each call of `refine_trivial` (`rdi = r + 328`) or `refine_cells` (`rdi = r + 216`), and
zeroes all 41 words before it returns. A Footprint call cannot leave pointers in memory and
cannot compare pointers (`Footprint.view` erases them), so the callee structs cannot be
prefilled by the caller or kept as outputs: they are scratch.

`Cert` is what each call of the C function in the verified Clight run certifies
(`Logic.recordedFunctions`), as `RefineCells.Cert`.
-/

namespace NautyVerified.RefineCore

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word
open NautyVerified.RefineCells (len byteNat natByte)

/-- `int refine_core(struct nv_ref *)`. -/
def sg : signature := ⟨[.Xptr], .Xint, cc_default⟩

/-- `struct nv_ref`'s loaded fields. The loaded values follow the argument: indices 1 to 9
are the pointers `g, lab, ptn, numcells, count, active, workset, bucket, workperm`, 10 to 12
the `int` fields `level, m, n`. -/
def fields : List (Nat × Nat × memory_chunk) :=
  [(0, 0, .Mint64), (0, 8, .Mint64), (0, 16, .Mint64), (0, 24, .Mint64), (0, 32, .Mint64),
   (0, 40, .Mint64), (0, 48, .Mint64), (0, 56, .Mint64), (0, 64, .Mint64),
   (0, 72, .Mint32), (0, 76, .Mint32), (0, 80, .Mint32)]

/-- The offset of the scratch in `struct nv_ref`. -/
def scratchOff : Nat := 88

/-- The regions, in the order of `RefineCore.encode`. The `set` arrays (the graph, `active`
and `workset`) are wide: each word may hold a `long`'s fragments. `posp` is the `4n` bytes at
`4(n+2)` from `bucket`, in `bucket`'s block just after `bucket`'s region. The scratch is in
the struct's block, after its loaded fields. -/
def regions (vs : List val) : List Region :=
  let m := len vs[11]?
  let n := len vs[12]?
  [⟨1, 8 * m * n, false, 0, true⟩, ⟨2, 4 * n, true, 0, false⟩, ⟨3, 4 * n, true, 0, false⟩,
   ⟨4, 4, true, 0, false⟩, ⟨5, 4 * n, true, 0, false⟩, ⟨6, 8 * m, true, 0, true⟩,
   ⟨7, 8 * m, true, 0, true⟩, ⟨8, 4 * (n + 2), true, 0, false⟩, ⟨9, 4 * n, true, 0, false⟩,
   ⟨8, 4 * n, true, 4 * (n + 2), false⟩, ⟨0, scratchLen, true, scratchOff, false⟩]

/-- The computation on the viewed arguments and fields and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[10]?, vs[11]?, vs[12]? with
  | some (val.Vint level), some (val.Vint m), some (val.Vint n) =>
    (onBytes (intOfZ (Int.signed level)) (intOfZ (Int.signed m)) (intOfZ (Int.signed n))
        (ins.map (·.map byteNat))).map
      fun (c, outs) => (.Vint (ir c), outs.map (·.map natByte))
  | _, _, _ => none

theorem callRun_int {vs ins res outs} (h : callRun vs ins = some (res, outs)) : ∃ n, res = .Vint n := by
  unfold callRun at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- `refine_core` as a footprint call. -/
def spec : Spec where
  sg := sg
  fields := fields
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

end NautyVerified.RefineCore
