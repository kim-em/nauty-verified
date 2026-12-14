import NautyVerified.Proofs.Bestcell.Rows
import NautyVerified.Proofs.Bestcell.Clear
import NautyVerified.Proofs.Bestcell.Argmax
import NautyVerified.Proofs.Bestcell.Reps
import NautyVerified.Proofs.Refine.CellsArgs
import NautyVerified.Proofs.BestcellCore.Spec
import NautyVerified.Logic.AgreesArr

/-!
# `bestcell_core` meets its specification

`coreSpec`: called on `&nv_bc_arg` with the struct holding the graph, `lab`, `ptn`, the arrays
`workperm` (`n` ints), `workset` (`M` words) and `bucket` (`n + 2` ints), and `level`, `m`,
`n` (`bcFields`), `bestcell_core` returns HexGraphIso's `bestcell ⟨g⟩ lab ptn level`
and changes only the three arrays (`Mod`), and the call is certified (`BestcellCore.Cert`).
`bestcellCore_satisfies` proves it for the C
function (`Bestcell/CoreSat.lean`): its nine loads (`wp_coreLoads`) set up `Frame`, then the
scan runs as `bestcell`'s body did.
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Spec.Bestcell NautyVerified.Source
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Alloc (Keep)
open NautyVerified.Proofs.Graph (GraphAt)
open NautyVerified.Proofs.Updatecan (tv)
open NautyVerified.Proofs.Refine (FieldsAt)
open NautyVerified.Proofs.Set (sk)
open Hex.GraphIso.Nauty (VSet cells)

local notation "N" => Block.nvCellsArg

/-! ## The struct -/

kernel_rfl fieldB_g : Exec.lvalOfField ge bcTy dense.id.«g» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 0), .Full)
kernel_rfl fieldB_lab : Exec.lvalOfField ge bcTy dense.id.«lab» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 8), .Full)
kernel_rfl fieldB_ptn : Exec.lvalOfField ge bcTy dense.id.«ptn» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 16), .Full)
kernel_rfl fieldB_workperm : Exec.lvalOfField ge bcTy dense.id.«workperm» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 24), .Full)
kernel_rfl fieldB_workset : Exec.lvalOfField ge bcTy dense.id.«workset» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 32), .Full)
kernel_rfl fieldB_bucket : Exec.lvalOfField ge bcTy dense.id.«bucket» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 40), .Full)
kernel_rfl fieldB_level : Exec.lvalOfField ge bcTy dense.id.«level» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 48), .Full)
kernel_rfl fieldB_m : Exec.lvalOfField ge bcTy dense.id.«m» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 52), .Full)
kernel_rfl fieldB_n : Exec.lvalOfField ge bcTy dense.id.«n» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 56), .Full)
kernel_rfl field_bc : Exec.lvalOfField ge Refine.argTy dense.id.«bc» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.zero, .Full)

/-- What `bestcell` stores in `nv_bc_arg`, the last first. -/
def bcFields (n : Nat) (bg : block) (gofs : ptrofs) (bl : block) (lofs : ptrofs) (bp : block)
    (pofs : ptrofs) (level M : Nat) (bP bS bB : block) : List (Nat × memory_chunk × val) :=
  [(56, .Mint32, .Vint (ir n)),
   (52, .Mint32, .Vint (ir M)),
   (48, .Mint32, .Vint (ir level)),
   (40, .Mint64, .Vptr bB Ptrofs.zero),
   (32, .Mint64, .Vptr bS Ptrofs.zero),
   (24, .Mint64, .Vptr bP Ptrofs.zero),
   (16, .Mint64, .Vptr bp pofs),
   (8, .Mint64, .Vptr bl lofs),
   (0, .Mint64, .Vptr bg gofs)]

/-- What `bestcell_core` needs of the memory the struct points into: the graph, `lab`, `ptn`
and the three arrays holding `int`s and `long`s (so plain bytes), in pairwise distinct blocks
apart from the struct's. -/
structure CorePre {n : Nat} (m : mem) (bg : block) (gofs : ptrofs) (gw : Nat → Lib.Integers.int64)
    (grows : Array (VSet n)) (bl : block) (lofs : ptrofs) (lab : Array Nat) (bp : block)
    (pofs : ptrofs) (ptn : Array Nat) (level M : Nat) (bP bS bB : block) : Prop where
  graph : GraphAt m bg gofs gw grows M
  larr : ArrayAt m .Mint32 bl (intOfZ (Ptrofs.unsigned lofs)) (ints lab) n
  lsmall : ∀ j < n, lab[j]! < n
  parr : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n
  psize : ptn.size = n
  psmall : ∀ x < n, ptn[x]! < 2147483648
  plast : ptn[n - 1]! ≤ level
  levlt : level < 2147483648
  wpA : ∃ wpi : Nat → Lib.Integers.int, ArrayAt m .Mint32 bP 0 (fun i => .Vint (wpi i)) n
  wsA : ∃ wsw, ArrayAt m .Mint64 bS 0 (longs wsw) M
  wsP : ∃ ys : List byte, Mem.loadbytes m bS (Ptrofs.unsigned Ptrofs.zero)
    (ZArith.BinInt.Z.of_nat (8 * M)) = some (ys.map CompCert4Lean.Common.Memdata.memval.Byte)
  bkA : ∃ (bv : Nat → val) (bi : Nat → Lib.Integers.int), ArrayAt m .Mint32 bB 0 bv (n + 2) ∧
    ∀ i < n, bv i = .Vint (bi i)
  dGL : bg ≠ bl
  dGP : bg ≠ bp
  dLP : bl ≠ bp
  nN : ∀ z, z = bg ∨ z = bl ∨ z = bp ∨ z = bP ∨ z = bS ∨ z = bB → z ≠ N
  dPS : bP ≠ bS
  dPB : bP ≠ bB
  dSB : bS ≠ bB
  owned : ∀ z, z = bP ∨ z = bS ∨ z = bB → z ≠ bg ∧ z ≠ bl ∧ z ≠ bp
  n0 : 0 < n
  nlt : n < 1073741824
  M1 : 0 < M
  Mlt : M < 33554432
  nM : n ≤ 64 * M

/-- The parts of `workperm`, `workset` and `bucket` that `bestcell_core` may write: their
first `n`, `M` and `n` entries. -/
def coreOut (n M : Nat) (bP bS bB : block) : List Hybrid.Footprint.Loc :=
  [⟨bP, Ptrofs.zero, 4 * n, true, false⟩, ⟨bS, Ptrofs.zero, 8 * M, true, true⟩,
   ⟨bB, Ptrofs.zero, 4 * n, true, false⟩]

/-- `bestcell_core`'s specification: on `&nv_bc_arg` holding `bcFields`, it returns HexGraphIso's
`bestcell`, changes only `workperm`, `workset` and `bucket`, keeping their permissions,
writes only their first `n`, `M` and `n` entries, with plain bytes (`coreOut`), and certifies
the call (`BestcellCore.Cert`, the certificate `Logic.recordedFunctions` records for
`bestcell_core`). -/
def coreSpec {n : Nat} (bg : block) (gofs : ptrofs) (gw : Nat → Lib.Integers.int64)
    (grows : Array (VSet n)) (bl : block) (lofs : ptrofs) (lab : Array Nat) (bp : block)
    (pofs : ptrofs) (ptn : Array Nat) (level M : Nat) (bP bS bB : block) : FunSpec where
  pre args m := args = [.Vptr N Ptrofs.zero] ∧
    FieldsAt m (bcFields n bg gofs bl lofs bp pofs level M bP bS bB) ∧
    CorePre m bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB
  post args m t v m' := t = E0 ∧
    v = .Vlong (lr (Hex.GraphIso.Nauty.bestcell ⟨grows⟩ lab ptn level : Int)) ∧
    (Mod m m' bP bS bB ∧ Hybrid.Footprint.AgreesB m (coreOut n M bP bS bB) m') ∧
    BestcellCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m'

/-! ## The loads -/

variable {xi : ExternalCalls}

/-- `a->f`, for `a` pointing at `nv_bc_arg`. -/
theorem eval_afld {le : temp_env} {m : mem} {fld : ident} {t : type} {o : Nat}
    {c : memory_chunk} {v : val}
    (ha : PTree.get id.a le = some (.Vptr N Ptrofs.zero))
    (hl : Exec.lvalOfField ge bcTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m N (zOfInt o) = some v) :
    Exec.evalExpr ge empty_env le m (afld fld t) = some v := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  simp only [afld, Exec.evalExpr, ha, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode bcTy = .By_copy from rfl, typeof, hl, Exec.derefLoc,
    hmode, Mem.loadv, hu, hv]

/-- One load `x = a->f;`. -/
theorem wp_load1 {f : function} {Q : Post} {le : temp_env} {m : mem} {x fld : ident} {t : type}
    {o : Nat} {c : memory_chunk} {v : val} {rest : statement}
    (ha : PTree.get id.a le = some (.Vptr N Ptrofs.zero))
    (hl : Exec.lvalOfField ge bcTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m N (zOfInt o) = some v)
    (hQ : Wp xi ge f rest Q empty_env (PTree.set x v le) m) :
    Wp xi ge f (.Ssequence (sk (.Sset x (afld fld t))) rest) Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_afld ha hl ho hmode hv]
  simp only [seqPost, Post.after, E0_append]
  exact hQ

/-- `bestcell_core`'s temporaries on entry. -/
def coreEntry : temp_env :=
  PTree.set id.a (.Vptr N Ptrofs.zero) (create_undef_temps dense.fn.bestcell_core.fn_temps)

/-- `bestcell_core`'s temporaries after the loads. -/
def coreLoaded (n : Nat) (bg : block) (gofs : ptrofs) (bl : block) (lofs : ptrofs) (bp : block)
    (pofs : ptrofs) (level M : Nat) (bP bS bB : block) : temp_env :=
  PTree.set id.n (.Vint (ir n))
  (PTree.set id.m (.Vint (ir M))
  (PTree.set id.level (.Vint (ir level))
  (PTree.set id.bk (.Vptr bB Ptrofs.zero)
  (PTree.set id.ws (.Vptr bS Ptrofs.zero)
  (PTree.set id.wp (.Vptr bP Ptrofs.zero)
  (PTree.set id.ptn (.Vptr bp pofs)
  (PTree.set id.lab (.Vptr bl lofs)
  (PTree.set id.g (.Vptr bg gofs) coreEntry))))))))

/-- The nine loads: the temporaries then hold the fields `bestcell` stored. -/
theorem wp_coreLoads {f : function} {Q : Post} {m : mem} {rest : statement} {n : Nat}
    {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs} {bp : block} {pofs : ptrofs}
    {level M : Nat} {bP bS bB : block}
    (hf : FieldsAt m (bcFields n bg gofs bl lofs bp pofs level M bP bS bB))
    (hQ : Wp xi ge f rest Q empty_env (coreLoaded n bg gofs bl lofs bp pofs level M bP bS bB) m) :
    Wp xi ge f (coreLoads rest) Q empty_env coreEntry m := by
  have g : ∀ o c v, (o, c, v) ∈ bcFields n bg gofs bl lofs bp pofs level M bP bS bB →
      Mem.load c m N (zOfInt o) = some v := fun o c v h => hf _ h
  refine wp_load1 rfl fieldB_g (by decide) (by rfl) (g 0 .Mint64 (.Vptr bg gofs) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_lab (by decide) (by rfl) (g 8 .Mint64 (.Vptr bl lofs) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_ptn (by decide) (by rfl) (g 16 .Mint64 (.Vptr bp pofs) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_workperm (by decide) (by rfl) (g 24 .Mint64 (.Vptr bP Ptrofs.zero) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_workset (by decide) (by rfl) (g 32 .Mint64 (.Vptr bS Ptrofs.zero) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_bucket (by decide) (by rfl) (g 40 .Mint64 (.Vptr bB Ptrofs.zero) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_level (by decide) (by rfl) (g 48 .Mint32 (.Vint (ir level)) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_m (by decide) (by rfl) (g 52 .Mint32 (.Vint (ir M)) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_n (by decide) (by rfl) (g 56 .Mint32 (.Vint (ir n)) (by simp [bcFields])) ?_
  exact hQ

end NautyVerified.Proofs.Bestcell
