import NautyVerified.Logic.Footprint
import NautyVerified.Word.Repr
import NautyVerified.Proofs.RefineCells.Model

/-!
# `refine_cells` as a footprint call

`spec` is the `Footprint.Spec` of `long refine_cells(struct nv_cells *a)`: the
struct fields it loads, the eleven regions it reads (`RefineCells.encode` lists
them) and the computation `RefineCells.onBytes`. Its external semantics is
`Footprint.Sem spec`, and the assembly replacement is proved against it.

`Cert` is what each call of the C function in the verified Clight run
certifies (`Logic.recordedFunctions`): an event of `Sem spec` from the call's
arguments and entry memory, with the call's result, whose memory has the
contents of the call's exit memory. The C proof obtains it from
`Footprint.sem_of_agrees`.
-/

namespace NautyVerified.RefineCells

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word

/-- `long refine_cells(struct nv_cells *)`. -/
def sg : signature := ⟨[.Xptr], .Xlong, cc_default⟩

/-- `struct nv_cells`: `g 0, lab 8, ptn 16, numcells 24, count 32, active 40,
workset 48, bucket 56, workperm 64` (pointers), `level 72, m 76, n 80, wlo 84,
wn 88` (`int`), `hint 92, maxpos 96` (`int`, a region) and `longcode 104`
(`long`). The loaded values follow the argument: indices 1 to 9 are the
pointers, 10 to 14 the `int` fields and 15 `longcode`. -/
def fields : List (Nat × Nat × memory_chunk) :=
  [(0, 0, .Mint64), (0, 8, .Mint64), (0, 16, .Mint64), (0, 24, .Mint64), (0, 32, .Mint64),
   (0, 40, .Mint64), (0, 48, .Mint64), (0, 56, .Mint64), (0, 64, .Mint64),
   (0, 72, .Mint32), (0, 76, .Mint32), (0, 80, .Mint32), (0, 84, .Mint32), (0, 88, .Mint32),
   (0, 104, .Mint64)]

/-- A non-negative `int` argument as a length. -/
def len : Option val → Nat
  | some (.Vint i) => (intOfZ (Int.signed i)).toNat
  | _ => 0

/-- The regions, in the order of `RefineCells.encode`. The `set` arrays (the graph,
`active` and `workset`) are wide: each word may hold a `long`'s fragments. `posp` (last) is
the `4n` bytes at `4(n+2)` from `bucket`, in `bucket`'s block just after `bucket`'s region. -/
def regions (vs : List val) : List Region :=
  let m := len vs[11]?
  let n := len vs[12]?
  [⟨1, 8 * m * n, false, 0, true⟩, ⟨2, 4 * n, true, 0, false⟩, ⟨3, 4 * n, true, 0, false⟩,
   ⟨4, 4, true, 0, false⟩, ⟨5, 4 * n, true, 0, false⟩, ⟨6, 8 * m, true, 0, true⟩,
   ⟨7, 8 * m, false, 0, true⟩, ⟨8, 4 * (n + 2), true, 0, false⟩, ⟨9, 4 * n, true, 0, false⟩,
   ⟨0, 8, true, 92, false⟩, ⟨8, 4 * n, true, 4 * (n + 2), false⟩]

/-- A CompCert byte as a `Nat` below 256. -/
def byteNat (x : byte) : Nat := (intOfZ (Byte.unsigned x)).toNat

/-- A `Nat` as a CompCert byte. -/
def natByte (v : Nat) : byte := Byte.repr (zOfInt v)

/-- The computation on the viewed arguments and fields and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[10]?, vs[11]?, vs[12]?, vs[13]?, vs[14]?, vs[15]? with
  | some (val.Vint level), some (val.Vint m), some (val.Vint n), some (val.Vint wlo), some (val.Vint wn),
      some (val.Vlong lc) =>
    (onBytes (intOfZ (Int.signed level)) (intOfZ (Int.signed m)) (intOfZ (Int.signed n))
        (intOfZ (Int.signed wlo)) (intOfZ (Int.signed wn)) (intOfZ (Int64.signed lc))
        (ins.map (·.map byteNat))).map
      fun (lc', outs) => (.Vlong (lr lc'), outs.map (·.map natByte))
  | _, _, _, _, _, _ => none

theorem callRun_long {vs ins res outs} (h : callRun vs ins = some (res, outs)) : ∃ n, res = .Vlong n := by
  unfold callRun at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- `refine_cells` as a footprint call. -/
def spec : Spec where
  sg := sg
  fields := fields
  regions := regions
  run := callRun
  scalar h := .inr (callRun_long h)
  typed h := by obtain ⟨_, rfl⟩ := callRun_long h; trivial

/-- What a call of the C function certifies: the footprint call's semantics
yields the same result from the same entry memory, in a memory with the same
contents as the C function's exit memory (`SameContents.Same`; the two can
differ only in how CompCert represents unchanged locations). -/
def Cert (ge : CompCert4Lean.Common.Globalenvs.Senv.t) (args : List val) (m : mem) (v : val)
    (m' : mem) : Prop :=
  ∃ m'', Sem spec ge args m CompCert4Lean.Common.Events.E0 v m'' ∧
    NautyVerified.Hybrid.SameContents.Same m' m''

end NautyVerified.RefineCells
