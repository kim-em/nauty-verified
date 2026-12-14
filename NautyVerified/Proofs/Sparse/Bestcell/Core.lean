import NautyVerified.Proofs.Sparse.Bestcell.Count
import NautyVerified.Proofs.Sparse.Bestcell.Args
import NautyVerified.Proofs.Sparse.BestcellSgCore.Spec
import NautyVerified.Proofs.Sparse.Sort.Pivot
import NautyVerified.Spec.Processnode

/-!
# `bestcell_sg_core`'s specification

`coreSpec`: called on `&nv_bcsg_arg` with the struct holding `v`, `d`, `e` (with `elen`
entries), `lab`, `ptn`, the arrays `work1` to `work4` (`n` ints each), `level` and `n`
(`bcsgFields`), `bestcell_sg_core` returns HexGraphIso's `Sparse.bestcell (ofGraph G) lab ptn
level` as a `long` and changes only the four arrays (`CorePost`), keeping them `int` and `HITS`
(`work3`) natural below `2^31`; and the call is certified: `Sparse.BestcellSgCore.Cert`, its
footprint semantics up to the contents of memory, as `Logic.recordedFunctions` asks.
`bestcellSgCore_satisfies` (`CoreSat.lean`) proves it for the C function; the eleven loads
(`wp_coreLoads`) are here.

`CorePre` also records what the footprint form of the call reads: every region holds `int`s
(`eint`, `wA`), `e` has `elen ≥ 1` entries (`nv_sg_e0` for a graph without edges), and the
struct and the nine regions' blocks are pairwise distinct (`wdist`, `wapart`, `rdist`, `rnb`,
`wnb`).
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse NautyVerified.Program
open NautyVerified.Proofs.Sparse.Isautom (sk tv tl iat lat cast_l_i)
open NautyVerified.Proofs.Alloc (DynAt Keep)
open Hex.GraphIso.Nauty.Sparse (Graph)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

local notation "NB" => Refine.Block.nvBcsgArg

/-- What `bestcell_sg` stores in `nv_bcsg_arg`, the last first (`elen` and `e` after the
`nv_sg_e0` fix). -/
def bcsgFields (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (elen : Nat) (bl : block) (lofs : ptrofs) (bp : block) (pofs : ptrofs) (level n : Nat)
    (w : Fin 4 → block) : List (Nat × memory_chunk × val) :=
  [(72, .Mint64, .Vlong (lr elen)),
   (16, .Mint64, .Vptr be eo),
   (84, .Mint32, .Vint (ir n)),
   (80, .Mint32, .Vint (ir level)),
   (64, .Mint64, .Vptr (w 3) Ptrofs.zero),
   (56, .Mint64, .Vptr (w 2) Ptrofs.zero),
   (48, .Mint64, .Vptr (w 1) Ptrofs.zero),
   (40, .Mint64, .Vptr (w 0) Ptrofs.zero),
   (32, .Mint64, .Vptr bp pofs),
   (24, .Mint64, .Vptr bl lofs),
   (8, .Mint64, .Vptr bd dofs),
   (0, .Mint64, .Vptr bv vo)]

/-- What `bestcell_sg_core` needs of the memory the struct points into. -/
structure CorePre {n : Nat} (m : mem) (G : Hex.SparseGraph n) (bv : block) (vo : ptrofs)
    (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs) (elen : Nat) (bl : block)
    (lofs : ptrofs) (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level : Nat)
    (w : Fin 4 → block) : Prop where
  varr : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals G) n
  darr : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals G) n
  earr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals G) G.neighbors.size
  eint : ∃ ev : Nat → Lib.Integers.int,
    ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (fun j => .Vint (ev j)) elen
  elenEq : elen = if G.neighbors.size = 0 then 1 else G.neighbors.size
  larr : ArrayAt m .Mint32 bl (intOfZ (Ptrofs.unsigned lofs)) (ints lab) n
  lsmall : ∀ j < n, lab[j]! < n
  lonto : ∀ p < n, ∃ j < n, lab[j]! = p
  parr : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n
  psize : ptn.size = n
  psmall : ∀ x < n, ptn[x]! < 2147483648
  plast : ptn[n - 1]! ≤ level
  levlt : level < 2147483648
  wA : ∀ k, ∃ W : Nat → Lib.Integers.int, ArrayAt m .Mint32 (w k) 0 (fun i => .Vint (W i)) n
  wdist : ∀ k k', k ≠ k' → w k ≠ w k'
  wapart : ∀ k, ∀ z ∈ [bv, bd, be, bl, bp], w k ≠ z
  rdist : [bv, bd, be, bl, bp].Pairwise (· ≠ ·)
  rnb : ∀ z ∈ [bv, bd, be, bl, bp], z ≠ NB
  wnb : ∀ k, w k ≠ NB
  n0 : 0 < n
  nlt : n < 1073741824

/-- What `bestcell_sg_core` leaves: only the four arrays changed, each keeping its header; those
that held `int`s still do, and `HITS` holding naturals below `2^31` still does. -/
def CorePost (m m' : mem) (w : Fin 4 → block) (n : Nat) : Prop :=
  Mod m m' w ∧ IKeeps m m' w ∧ (∀ c, n ≤ c → HitsOk m c (w 2) → HitsOk m' c (w 2)) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z)

/-- `bestcell_sg_core`'s specification. -/
def coreSpec {n : Nat} (G : Hex.SparseGraph n) (bv : block) (vo : ptrofs) (bd : block)
    (dofs : ptrofs) (be : block) (eo : ptrofs) (elen : Nat) (bl : block) (lofs : ptrofs)
    (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level : Nat)
    (w : Fin 4 → block) : FunSpec where
  pre args m := args = [.Vptr NB Ptrofs.zero] ∧
    BFieldsAt m (bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w) ∧
    CorePre m G bv vo bd dofs be eo elen bl lofs lab bp pofs ptn level w
  post _ m t v m' := t = E0 ∧
    v = .Vlong (lr (Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level : Int)) ∧
    Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level ≤ n ∧ CorePost m m' w n ∧
    NautyVerified.Sparse.BestcellSgCore.Cert (Genv.to_senv sge.genv_genv) [.Vptr NB Ptrofs.zero] m v m'

/-! ## The loads -/

variable {xi : ExternalCalls}

/-- `a->f`, for `a` pointing at `nv_bcsg_arg`. -/
theorem eval_afld {le : temp_env} {m : mem} {fld : ident} {t : type} {o : Nat}
    {c : memory_chunk} {v : val}
    (ha : PTree.get id.a le = some (.Vptr NB Ptrofs.zero))
    (hl : BFieldOfs fld o) (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m NB (zOfInt o) = some v) :
    Exec.evalExpr sge empty_env le m (afld fld t) = some v := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  simp only [afld, Exec.evalExpr, ha, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode bcsgTy = .By_copy from rfl, typeof,
    show Exec.lvalOfField sge bcsgTy fld (.Vptr NB Ptrofs.zero) = _ from hl, Exec.derefLoc,
    hmode, Mem.loadv, hu, hv]

/-- One load `x = a->f;`. -/
theorem wp_load1 {Q : Logic.Post} {le : temp_env} {m : mem} {x fld : ident} {t : type}
    {o : Nat} {c : memory_chunk} {v : val} {rest : statement}
    (ha : PTree.get id.a le = some (.Vptr NB Ptrofs.zero))
    (hl : BFieldOfs fld o) (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m NB (zOfInt o) = some v)
    (hQ : Wp xi sge F rest Q empty_env (PTree.set x v le) m) :
    Wp xi sge F (.Ssequence (sk (.Sset x (afld fld t))) rest) Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_afld ha hl ho hmode hv]
  simp only [seqPost, Logic.Post.after, E0_append]
  exact hQ

/-- `bestcell_sg_core`'s temporaries on entry. -/
def coreEntry : temp_env :=
  PTree.set id.a (.Vptr NB Ptrofs.zero) (create_undef_temps F.fn_temps)

/-- `bestcell_sg_core`'s temporaries after the loads. -/
def coreLoaded (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (bl : block) (lofs : ptrofs) (bp : block) (pofs : ptrofs) (level n : Nat)
    (w : Fin 4 → block) : temp_env :=
  PTree.set id.n (.Vint (ir n))
  (PTree.set id.level (.Vint (ir level))
  (PTree.set id.work4 (.Vptr (w 3) Ptrofs.zero)
  (PTree.set id.work3 (.Vptr (w 2) Ptrofs.zero)
  (PTree.set id.work2 (.Vptr (w 1) Ptrofs.zero)
  (PTree.set id.work1 (.Vptr (w 0) Ptrofs.zero)
  (PTree.set id.ptn (.Vptr bp pofs)
  (PTree.set id.lab (.Vptr bl lofs)
  (PTree.set id.e (.Vptr be eo)
  (PTree.set id.d (.Vptr bd dofs)
  (PTree.set id.v (.Vptr bv vo) coreEntry))))))))))

/-- The eleven loads: the temporaries then hold the fields `bestcell_sg` stored. -/
theorem wp_coreLoads {Q : Logic.Post} {m : mem} {rest : statement} {bv : block} {vo : ptrofs}
    {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat} {bl : block}
    {lofs : ptrofs} {bp : block} {pofs : ptrofs} {level n : Nat} {w : Fin 4 → block}
    (hf : BFieldsAt m (bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w))
    (hQ : Wp xi sge F rest Q empty_env (coreLoaded bv vo bd dofs be eo bl lofs bp pofs level n w) m) :
    Wp xi sge F (coreLoads rest) Q empty_env coreEntry m := by
  have g : ∀ o c v, (o, c, v) ∈ bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w →
      Mem.load c m NB (zOfInt o) = some v := fun o c v h => hf _ h
  refine wp_load1 rfl field_v (by decide) (by rfl)
    (g 0 .Mint64 (.Vptr bv vo) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_d (by decide) (by rfl)
    (g 8 .Mint64 (.Vptr bd dofs) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_e (by decide) (by rfl)
    (g 16 .Mint64 (.Vptr be eo) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_lab (by decide) (by rfl)
    (g 24 .Mint64 (.Vptr bl lofs) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_ptn (by decide) (by rfl)
    (g 32 .Mint64 (.Vptr bp pofs) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_w1 (by decide) (by rfl)
    (g 40 .Mint64 (.Vptr (w 0) Ptrofs.zero) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_w2 (by decide) (by rfl)
    (g 48 .Mint64 (.Vptr (w 1) Ptrofs.zero) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_w3 (by decide) (by rfl)
    (g 56 .Mint64 (.Vptr (w 2) Ptrofs.zero) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_w4 (by decide) (by rfl)
    (g 64 .Mint64 (.Vptr (w 3) Ptrofs.zero) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_level (by decide) (by rfl)
    (g 80 .Mint32 (.Vint (ir level)) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_n (by decide) (by rfl)
    (g 84 .Mint32 (.Vint (ir n)) (by simp [bcsgFields])) ?_
  exact hQ

end NautyVerified.Proofs.Sparse.Bestcell
