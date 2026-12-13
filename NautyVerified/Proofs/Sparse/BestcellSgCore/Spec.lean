import NautyVerified.Proofs.Sparse.RefineSg.Spec
import NautyVerified.Proofs.Sparse.BestcellSgCore.Model

/-!
# `bestcell_sg_core` as a footprint call

`spec` is the `Footprint.Spec` of `long bestcell_sg_core(struct nv_bcsg *a)`: the struct
fields it loads, the nine regions it reads (`BestcellSgCore.encode` lists them) and the
computation `BestcellSgCore.onBytes`. Its external semantics is `Footprint.Sem spec`, and
the assembly replacement (`asm/bestcell_sg_core.S`) is proved against it.

`Cert` is what each call of the C function in the verified Clight run certifies
(`Logic.recordedFunctions`), as `RefineCells.Cert`.
-/

namespace NautyVerified.Sparse.BestcellSgCore

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word
open NautyVerified.Sparse.RefineSg (len byteNat natByte)

/-- `long bestcell_sg_core(struct nv_bcsg *)`. -/
def sg : signature := ⟨[.Xptr], .Xlong, cc_default⟩

/-- `struct nv_bcsg`: `v 0, d 8, e 16, lab 24, ptn 32, w1 40, w2 48, w3 56, w4 64`
(pointers), `elen 72` (`size_t`), `level 80, n 84` (`int`); size 88. The loaded values
follow the argument: indices 1 to 9 are the pointers, 10 is `elen`, 11 and 12 the `int`
fields. -/
def fields : List (Nat × Nat × memory_chunk) :=
  [(0, 0, .Mint64), (0, 8, .Mint64), (0, 16, .Mint64), (0, 24, .Mint64), (0, 32, .Mint64),
   (0, 40, .Mint64), (0, 48, .Mint64), (0, 56, .Mint64), (0, 64, .Mint64),
   (0, 72, .Mint64), (0, 80, .Mint32), (0, 84, .Mint32)]

/-- The regions, in the order of `BestcellSgCore.encode`. `v` (`size_t`) is wide: each word
may hold a `long`'s fragments, as in `RefineSg.regions`. `e` has `elen` entries (the
caller's `nde`, or `1` with `nv_bcsg_e0` when the graph has no edges). The work arrays are
their first `4n` bytes and written. -/
def regions (vs : List val) : List Region :=
  let elen := len vs[10]?
  let n := len vs[12]?
  [⟨1, 8 * n, false, 0, true⟩, ⟨2, 4 * n, false, 0, false⟩, ⟨3, 4 * elen, false, 0, false⟩,
   ⟨4, 4 * n, false, 0, false⟩, ⟨5, 4 * n, false, 0, false⟩,
   ⟨6, 4 * n, true, 0, false⟩, ⟨7, 4 * n, true, 0, false⟩, ⟨8, 4 * n, true, 0, false⟩,
   ⟨9, 4 * n, true, 0, false⟩]

/-- The computation on the viewed arguments and fields and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[10]?, vs[11]?, vs[12]? with
  | some (val.Vlong el), some (val.Vint level), some (val.Vint n) =>
    (onBytes (intOfZ (Int64.signed el)) (intOfZ (Int.signed level)) (intOfZ (Int.signed n))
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

/-- `bestcell_sg_core` as a footprint call. -/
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

end NautyVerified.Sparse.BestcellSgCore
