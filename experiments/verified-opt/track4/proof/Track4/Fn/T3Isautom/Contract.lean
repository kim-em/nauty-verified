import Track4.Fn.T3Isautom.ExGlue
import Track4.Lib.Dispatch

/-!
# `t3_isautom` in the dense image: the contract of `isautom`'s dispatch slot (Tier C)

`chunk058` (`t3_isautom`, at `0x40a440`) is `jmp t3_iaex` followed by the old body `iaProg`;
`dense_ia` (`ExGlue`: the fast path `t3_iaex`, or the fallback to the old body) runs in the dense
program; IA's `run_isautom` turns the model's answer into HexGraphIso's
`isautom`. The statement is `Dispatch.IsautomC` at `isautomA = 0x40a440`, unchanged.
-/

namespace Track3.Isautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense Track4.NautyState Track4.Dispatch
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

theorem t3_isautom_entry :
    (letI := chunk058_WF; chunk058.toExecutable.addrOf 0) = Int64.ofInt isautomA := by
  rw [chunk058_exe]
  letI := chunk058_layout; decide

/-- **`t3_isautom` meets `isautom`'s dispatch contract** (`IsautomC`, entry `isautomA`). -/
theorem dense_t3_isautom_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat) (M : Nat) (R : Mem 64 → Prop)
    (ra : Int64) : IsautomC (Int64.ofInt isautomA) rows g gw pp perm M R ra := by
  unfold IsautomC
  refine ProcSpec.of_step1 fun t ⟨hcall, hrdi, hrsi, _, hrcx, hr8, hrows, hperm, hnM, hM64,
    _, _⟩ => ?_
  have hrun := run_isautom rows perm M gw (fun i => (perm[i]! : Int)) hrows hperm hnM hM64
    (fun _ _ => rfl)
  rw [denseImage_exe, ← t3_isautom_entry, chunk058_exe]
  exact dense_ia t ra R M g gw pp perm rows hcall hrdi hrsi hrcx hr8 hrows hperm ⟨hnM, hM64⟩ _ hrun

end Track3.Isautom
