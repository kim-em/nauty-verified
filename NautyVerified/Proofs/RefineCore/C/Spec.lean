import NautyVerified.Proofs.Refine.Satisfies
import NautyVerified.Proofs.RefineCore.Spec

/-!
# The specification of the C `refine_core`

`refineCoreSpec L bR …`: `int refine_core(struct nv_ref *r)` called on `r = &bR[0]`, where
the struct holds `refine`'s arguments and work arrays after its allocations (`FieldsR`), its
scratch `[88, 416)` is zero (`ScratchZero`) and the work arrays hold `int`s and `long`s up to
their capacities (`WorkWords`, the shape of `Alloc.IntsOk` / `Alloc.LongsOk`), returns
HexGraphIso's `refine`'s code, leaves memory holding `refine`'s result, writes only the
refinement's blocks and the struct, leaves the scratch zero again and certifies its call
(`RefineCore.Cert`, as each recorded function does). `L` is the post-allocation `Loc`, as
`refine`'s body saw it after its `DYNALLOC1`s.

`RefineCoreSat xi`: the C function meets `refineCoreSpec` on every location. It is the
statement of `refineCore_satisfies`; the wrapper proof (`Refine/Wrapper.lean`) takes it as a
hypothesis until it is proved.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty

/-- The twelve loaded fields of the `struct nv_ref` in block `bR` at offset 0:
`g, lab, ptn, numcells, count, active, workset, bucket, workperm, level, m, n`. -/
def FieldsR (m : mem) (bR : block) (L : Loc) (n : Nat) : Prop :=
  Mem.load .Mint64 m bR (zOfInt 0) = some (.Vptr L.bg L.gofs) ∧
  Mem.load .Mint64 m bR (zOfInt 8) = some (.Vptr L.bl L.lofs) ∧
  Mem.load .Mint64 m bR (zOfInt 16) = some (.Vptr L.bp L.pofs) ∧
  Mem.load .Mint64 m bR (zOfInt 24) = some (.Vptr L.bn L.nofs) ∧
  Mem.load .Mint64 m bR (zOfInt 32) = some (.Vptr L.bc L.cofs) ∧
  Mem.load .Mint64 m bR (zOfInt 40) = some (.Vptr L.ba L.aofs) ∧
  Mem.load .Mint64 m bR (zOfInt 48) = some (.Vptr L.bS Ptrofs.zero) ∧
  Mem.load .Mint64 m bR (zOfInt 56) = some (.Vptr L.bB Ptrofs.zero) ∧
  Mem.load .Mint64 m bR (zOfInt 64) = some (.Vptr L.bW Ptrofs.zero) ∧
  Mem.load .Mint32 m bR (zOfInt 72) = some (.Vint (ir L.level)) ∧
  Mem.load .Mint32 m bR (zOfInt 76) = some (.Vint (ir L.M)) ∧
  Mem.load .Mint32 m bR (zOfInt 80) = some (.Vint (ir n))

/-- The scratch `[88, 416)` of the struct in `bR`: 41 writable words of zero bytes. -/
def ScratchZero (m : mem) (bR : block) : Prop :=
  ∀ i < 41, Mem.loadbytes m bR (zOfInt (88 + 8 * i : Nat)) (zOfInt 8) =
      some (encode_val .Mint64 (.Vlong Int64.zero)) ∧
    Mem.valid_access m .Mint64 bR (zOfInt (88 + 8 * i : Nat)) .Writable

/-- `count` holds `n` `int`s, and the work arrays `int`s and `long`s up to their capacities
(the shape of `Alloc.IntsOk` and `Alloc.LongsOk`): every region `refine_core` reads holds plain
bytes or `long` words. -/
def WorkWords (n : Nat) (L : Loc) (m : mem) : Prop :=
  (∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (v i)) n) ∧
  (∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (v i)) L.capW) ∧
  (∃ v : Nat → Lib.Integers.int64, ArrayAt m .Mint64 L.bS 0 (fun i => .Vlong (v i)) L.capS) ∧
  (∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (v i)) L.capB)

/-- What `refine_core` needs on entry: `refine`'s state after its allocations (`L` the
post-allocation locations), the struct's fields and zero scratch, and plain work arrays. -/
structure CorePre {n : Nat} (m : mem) (L : Loc) (bR : block) (ctx : Ctx n) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (aw : Nat → Lib.Integers.int64) : Prop where
  ok : Ok n L
  capS : L.M ≤ L.capS
  capB : 2 * n + 2 ≤ L.capB
  mem : Mem m L ctx (initSt lab ptn active numcells) aw
  valid : ∀ z ∈ L.blocks, Mem.valid_block m z
  apart : ∀ z ∈ L.blocks, z ≠ bR
  stOk : StOk n L.level (initSt lab ptn active numcells)
  ptnSmall : ∀ i < n, ptn[i]! < 2147483648
  ncLe : numcells ≤ n
  fields : FieldsR m bR L n
  scratch : ScratchZero m bR
  words : WorkWords n L m
  /-- The graph's rows are symmetric (`refine_cells`' model takes it). -/
  symm : GSymm ctx

/-- `refine_core` on the struct at `bR`. -/
def refineCoreSpec {n : Nat} (L : Loc) (bR : block) (ctx : Ctx n) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (aw : Nat → Lib.Integers.int64) : FunSpec where
  pre args m := args = [.Vptr bR Ptrofs.zero] ∧ CorePre m L bR ctx lab ptn active numcells aw
  post args m t v m' := t = E0 ∧
    v = .Vint (ir (refine ctx L.level lab ptn active numcells).longcode) ∧
    (∃ aw', Mem m' L ctx (refine ctx L.level lab ptn active numcells) aw') ∧
    Unch m m' (fun z => L.writes z ∨ z = bR) ∧ Alloc.KeepA m m' ∧
    FieldsR m' bR L n ∧ ScratchZero m' bR ∧ WorkWords n L m' ∧
    RefineCore.Cert (Genv.to_senv ge.genv_genv) args m v m'

/-- The statement of `refineCore_satisfies`: the C `refine_core` meets `refineCoreSpec`. -/
def RefineCoreSat (xi : ExternalCalls) : Prop :=
  ∀ {n : Nat} (L : Loc) (bR : block) (ctx : Ctx n) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (aw : Nat → Lib.Integers.int64),
    Satisfies xi ge (.Internal dense.fn.refine_core) (refineCoreSpec L bR ctx lab ptn active numcells aw)

end NautyVerified.Proofs.Refine
