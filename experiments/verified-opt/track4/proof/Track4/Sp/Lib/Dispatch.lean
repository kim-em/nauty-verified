import Track4.Sp.Lib.Link
import Track4.Sp.Lib.Heap
import Track4.Sp.Lib.RomInv

/-!
# The sparse dispatch bundle, under the dense names

The search's ported proofs take `hDB : Dispatch.DispatchBundle UA dR dR` (dense
`Lib/Dispatch.lean`). In the sparse image the bundle is `SparseDispatchBundle UA`
(`Lib/SparseDispatch.lean`: the contracts at the entries `dispatch_sparse` holds, both refinement
slots `refine_sg` at depth `refineSgD`, and `init`, `check`, `freedyn` too). Here

* `DispatchBundle UA dR dR1` extends `SparseDispatchBundle UA` by `dR = refineSgD` and
  `dR1 = refineSgD`, so `hDB.isautom`, `hDB.refine`, `hDB.userautom`, … are the sparse fields and
  a proof generic in `dR` instantiates it (`hDB.dR_eq`); `dispatchDepth = refineSgD`;
* `entry_*`: each `bssOf` slot value (`isautomA`, …, `S.refineFn`, `initA`) is its contract's
  entry (all `rfl`: the slot values are the contracts' addresses);
* `refineFn_contract`: the contract of the procedure the `refine` slot holds, `refine_sg` (dense:
  `refine1` when `M = 1`);
* `Heap_eq`: the allocator predicate of `Sp/Lib/Heap.lean` is the contracts' `HeapS`.
-/

namespace Track4.Sp.Dispatch

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Hex.GraphIso.Nauty (VSet)
open Track4.SparseDispatch
open Track4.Sp.NautyState (SLoc isautomA testcanlabA updatecanA refineA refine1A cheapautomA
  targetcellA initA emitGeneratorA)

/-- **The dispatch bundle** (sparse): `SparseDispatchBundle UA`, with the refinement depths the
dense statements carry pinned to `refineSgD`. -/
structure DispatchBundle (UA : Prop) (dR dR1 : Nat) : Prop extends SparseDispatchBundle UA where
  dR_eq : dR = refineSgD
  dR1_eq : dR1 = refineSgD

/-- The refinement depth of the sparse bundle (dense `Fn/DenseDispatch.lean`'s
`dispatchDepth`). -/
abbrev dispatchDepth : Nat := refineSgD

theorem DispatchBundle.of {UA : Prop} (h : SparseDispatchBundle UA) :
    DispatchBundle UA dispatchDepth dispatchDepth :=
  { h with dR_eq := rfl, dR1_eq := rfl }

/-! ## The slots' values are the contracts' entries -/

theorem entry_isautom : Int64.ofInt isautomA = Int64.ofInt isautomSgA := rfl
theorem entry_testcanlab : Int64.ofInt testcanlabA = Int64.ofInt testcanlabSgA := rfl
theorem entry_updatecan : Int64.ofInt updatecanA = Int64.ofInt updatecanSgA := rfl
theorem entry_refine : Int64.ofInt refineA = Int64.ofInt refineSgA := rfl
theorem entry_refine1 : Int64.ofInt refine1A = Int64.ofInt refineSgA := rfl
theorem entry_cheapautom : Int64.ofInt cheapautomA = Int64.ofInt cheapautomSgA := rfl
theorem entry_targetcell : Int64.ofInt targetcellA = Int64.ofInt targetcellSgA := rfl
theorem entry_freedyn : Int64.ofInt Track4.Sp.NautyState.nausparseFreedynA =
    Int64.ofInt Track4.SparseDispatch.nausparseFreedynA := rfl
theorem entry_check : Int64.ofInt Track4.Sp.NautyState.nausparseCheckA =
    Int64.ofInt Track4.SparseDispatch.nausparseCheckA := rfl
theorem entry_init : Int64.ofInt initA = Int64.ofInt initSgA := rfl
theorem entry_emit : Int64.ofInt emitGeneratorA = Int64.ofInt emitGeneratorSA := rfl
theorem entry_refineFn (S : SLoc) : S.refineFn = refineSgA := rfl

/-- The contract of the procedure in the `refine` slot (`S.refineFn`, `refine_sg`), at the
value a call reads from it. -/
theorem refineFn_contract {UA : Prop} {dR : Nat} (hD : DispatchBundle UA dR dR) (S : SLoc)
    (rp : Int) (hrp : BitVec.ofInt 64 rp = BitVec.ofInt 64 S.refineFn) {n : Nat}
    (G : Hex.SparseGraph n) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat)
    (active : VSet n) (nc : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    RefineSgC (Int64.ofBitVec (BitVec.ofInt 64 rp)) G S.g S.gl S.M S.lab S.ptn level pnc pcnt
      pact pcode lab ptn active nc snSz sn R ra := by
  rw [hrp]
  exact hD.refine G S.g S.gl S.M S.lab S.ptn level pnc pcnt pact pcode lab ptn active nc snSz sn
    R ra

/-! ## The allocator -/

/-- `Sp/Lib/Heap.lean`'s `Heap` (the ported allocator contracts') is the dispatch contracts'
`HeapS`. -/
theorem Heap_eq : Track4.Sp.Heap = HeapS := rfl

end Track4.Sp.Dispatch
