import NautyVerified.Logic.Footprint
import NautyVerified.Word.Repr
import NautyVerified.Proofs.Sparse.RefineSg.Model

/-!
# `refine_sg_pure` as a footprint call (draft, unproved)

`spec` is the `Footprint.Spec` of `long refine_sg_pure(struct nv_sg *a)`: the struct
fields it loads, the thirteen regions it reads (`RefineSg.encode` lists them) and the
computation `RefineSg.onBytes`. Its external semantics is `Footprint.Sem spec`; both the
CompCert-compiled C (`experiments/hybrid/bench/sg_pure.py`) and `asm/refine_sg.S` are to
be proved against it, as for `RefineCells.spec`.
-/

namespace NautyVerified.Sparse.RefineSg

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Hybrid.Footprint NautyVerified.Word

/-- `long refine_sg_pure(struct nv_sg *)`. -/
def sg : signature := ⟨[.Xptr], .Xlong, cc_default⟩

/-- `struct nv_sg`: `lab 0, ptn 8, active 16, v 24, d 32, e 40, cst 48, act 56, hits 64,
hcl 72, vm1 80, vm2 88` (pointers), `vm1sz 96, vm2sz 104, elen 112` (`size_t`),
`longcode 120` (`long`), `level 128, n 132, m 136, nactive 140, init 144` (`int`), and the
written tail `numcells 148, mv1 152, mv2 156` (`int`), `stk 160` (80 `int`s) and `bm 480` (64 `long`s,
the asm's bitmap sort scratch, which must be zero on entry and is zero on exit), a
region. The loaded values follow the argument: indices 1 to 12 are the pointers, 13 to
16 the `size_t` and `long` fields, 17 to 21 the `int` fields. -/
def fields : List (Nat × Nat × memory_chunk) :=
  [(0, 0, .Mint64), (0, 8, .Mint64), (0, 16, .Mint64), (0, 24, .Mint64), (0, 32, .Mint64),
   (0, 40, .Mint64), (0, 48, .Mint64), (0, 56, .Mint64), (0, 64, .Mint64), (0, 72, .Mint64),
   (0, 80, .Mint64), (0, 88, .Mint64),
   (0, 96, .Mint64), (0, 104, .Mint64), (0, 112, .Mint64), (0, 120, .Mint64),
   (0, 128, .Mint32), (0, 132, .Mint32), (0, 136, .Mint32), (0, 140, .Mint32), (0, 144, .Mint32)]

/-- A non-negative `int` or `long` field as a length. -/
def len : Option val → Nat
  | some (.Vint i) => (intOfZ (Int.signed i)).toNat
  | some (.Vlong i) => (intOfZ (Int64.signed i)).toNat
  | _ => 0

/-- The regions, in the order of `RefineSg.encode`. `active` and `v` are wide: each word
may hold a `long`'s fragments. -/
def regions (vs : List val) : List Region :=
  let vm1sz := len vs[13]?
  let vm2sz := len vs[14]?
  let elen := len vs[15]?
  let n := len vs[18]?
  let m := len vs[19]?
  [⟨1, 4 * n, true, 0, false⟩, ⟨2, 4 * n, true, 0, false⟩, ⟨3, 8 * m, true, 0, true⟩,
   ⟨4, 8 * n, false, 0, true⟩, ⟨5, 4 * n, false, 0, false⟩, ⟨6, 4 * elen, false, 0, false⟩,
   ⟨7, 4 * n, true, 0, false⟩, ⟨8, 4 * n, true, 0, false⟩, ⟨9, 4 * n, true, 0, false⟩,
   ⟨10, 4 * n, true, 0, false⟩, ⟨11, 2 * vm1sz, true, 0, false⟩, ⟨12, 2 * vm2sz, true, 0, false⟩,
   ⟨0, 12 + 4 * 80 + 8 * 64, true, 148, false⟩]

/-- A CompCert byte as a `Nat` below 256. -/
def byteNat (x : byte) : Nat := (intOfZ (Byte.unsigned x)).toNat

/-- A `Nat` as a CompCert byte. -/
def natByte (v : Nat) : byte := Byte.repr (zOfInt v)

/-- The computation on the viewed arguments and fields and the region bytes. -/
def callRun (vs : List val) (ins : List (List byte)) : Option (val × List (List byte)) :=
  match vs[13]?, vs[14]?, vs[15]?, vs[16]?, vs[17]?, vs[18]?, vs[19]?, vs[20]?, vs[21]? with
  | some (val.Vlong s1), some (val.Vlong s2), some (val.Vlong el), some (val.Vlong lc),
      some (val.Vint level), some (val.Vint n), some (val.Vint m), some (val.Vint na), some (val.Vint init) =>
    (onBytes (intOfZ (Int64.signed s1)) (intOfZ (Int64.signed s2)) (intOfZ (Int64.signed el))
        (intOfZ (Int64.signed lc)) (intOfZ (Int.signed level)) (intOfZ (Int.signed n))
        (intOfZ (Int.signed m)) (intOfZ (Int.signed na)) (intOfZ (Int.signed init))
        (ins.map (·.map byteNat))).map
      fun (lc', outs) => (.Vlong (lr lc'), outs.map (·.map natByte))
  | _, _, _, _, _, _, _, _, _ => none

theorem callRun_long {vs ins res outs} (h : callRun vs ins = some (res, outs)) : ∃ n, res = .Vlong n := by
  unfold callRun at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- `refine_sg_pure` as a footprint call. -/
def spec : Spec where
  sg := sg
  fields := fields
  regions := regions
  run := callRun
  scalar h := .inr (callRun_long h)
  typed h := by obtain ⟨_, rfl⟩ := callRun_long h; trivial

/-- What a call of the C function certifies, as `RefineCells.Cert`. -/
def Cert (ge : CompCert4Lean.Common.Globalenvs.Senv.t) (args : List val) (m : mem) (v : val)
    (m' : mem) : Prop :=
  ∃ m'', Sem spec ge args m CompCert4Lean.Common.Events.E0 v m'' ∧
    NautyVerified.Hybrid.SameContents.Same m' m''

end NautyVerified.Sparse.RefineSg
