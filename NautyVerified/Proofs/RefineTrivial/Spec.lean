import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Proofs.RefineTrivial.Model

/-!
# `refine_trivial` as a footprint call

`spec` is the `Footprint.Spec` of `long refine_trivial(struct nv_triv *a)`: the struct
fields it loads, the eight regions it reads (`RefineTrivial.encode` lists them) and the
computation `RefineTrivial.onBytes`. Its external semantics is `Footprint.Sem spec`, and
the assembly replacement is proved against it. The struct's `bucket` field is loaded only
to locate `posp = bucket + (n + 2)`, the last region.

`Cert` is what each call of the C function in the verified Clight run certifies
(`Logic.recordedFunctions`), as `RefineCells.Cert`.
-/

namespace NautyVerified.RefineTrivial

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word
open NautyVerified.RefineCells (len byteNat natByte)

/-- `long refine_trivial(struct nv_triv *)`. -/
def sg : signature := ⟨[.Xptr], .Xlong, cc_default⟩

/-- `struct nv_triv`: `g 0, lab 8, ptn 16, numcells 24, count 32, active 40, bucket 48`
(pointers), `level 56, m 60, n 64, split1 68` (`int`), `hint 72` (`int`, a region) and
`longcode 80` (`long`); size 88. The loaded values follow the argument: indices 1 to 6 are
the pointers up to `active`, 7 to 10 the `int` fields, 11 `longcode` and 12 `bucket`
(appended last, so the other indices are those of the routine before `posp`). -/
def fields : List (Nat × Nat × memory_chunk) :=
  [(0, 0, .Mint64), (0, 8, .Mint64), (0, 16, .Mint64), (0, 24, .Mint64), (0, 32, .Mint64),
   (0, 40, .Mint64), (0, 56, .Mint32), (0, 60, .Mint32), (0, 64, .Mint32), (0, 68, .Mint32),
   (0, 80, .Mint64), (0, 48, .Mint64)]

/-- The regions, in the order of `RefineTrivial.encode`. The `set` arrays (the graph and
`active`) are wide: each word may hold a `long`'s fragments. `posp` is the `4n` bytes at
`4(n+2)` from `bucket`. -/
def regions (vs : List val) : List Region :=
  let m := len vs[8]?
  let n := len vs[9]?
  [⟨1, 8 * m * n, false, 0, true⟩, ⟨2, 4 * n, true, 0, false⟩, ⟨3, 4 * n, true, 0, false⟩,
   ⟨4, 4, true, 0, false⟩, ⟨5, 4 * n, true, 0, false⟩, ⟨6, 8 * m, true, 0, true⟩,
   ⟨0, 4, true, 72, false⟩, ⟨12, 4 * n, true, 4 * (n + 2), false⟩]

/-- The computation on the viewed arguments and fields and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[7]?, vs[8]?, vs[9]?, vs[10]?, vs[11]? with
  | some (val.Vint level), some (val.Vint m), some (val.Vint n), some (val.Vint split1),
      some (val.Vlong lc) =>
    (onBytes (intOfZ (Int.signed level)) (intOfZ (Int.signed m)) (intOfZ (Int.signed n))
        (intOfZ (Int.signed split1)) (intOfZ (Int64.signed lc))
        (ins.map (·.map byteNat))).map
      fun (lc', outs) => (.Vlong (lr lc'), outs.map (·.map natByte))
  | _, _, _, _, _ => none

theorem callRun_long {vs ins res outs} (h : callRun vs ins = some (res, outs)) : ∃ n, res = .Vlong n := by
  unfold callRun at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- `refine_trivial` as a footprint call. -/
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

end NautyVerified.RefineTrivial
