import Track4.Fn.T3Refine.Fast
import Track4.Fn.T3Refine.Init
import Track4.Fn.T3Refine.Split2
import Track4.Fn.T3Refine.Finish
import Track4.Fn.T3Refine.TrivCell
import Track4.Fn.T3Refine.NtPass

/-!
# `t3_refine` meets `RefineContract` (Tier C)

`dense_t3_refine_spec_of`: at `0x4098c0` (`t3_refine`'s entry) `RefineContract` holds, given the
old `refine`'s contract at `0x407d10` (`hold`, the guard's fallback) and the nontrivial pass
`SegNt`; `dense_t3_refine_spec` closes `SegNt` with `seg_nt`. The guard is `dense_guard`, the fast path `fast_spec` with the proved
segments `seg_start`, `seg_split2`, `seg_triv`, `seg_finish`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.RefineC (RefineContract)
open Hex.GraphIso.Nauty (VSet Ctx)

/-- **`t3_refine`'s contract**, from the old `refine`'s and `SegNt`. -/
theorem dense_t3_refine_spec_of (hNt : ∀ [WellFormedLayout t3Prog], SegNt) (d : Nat)
    (hd : 280 ≤ d) {n : Nat} (ctx : Ctx n) (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat)
    (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hold : RefineContract (Int64.ofInt oldRefineA) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra) :
    RefineContract (Int64.ofInt 0x4098c0) d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra :=
  t3_contract_of_fast d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn
    R ra hold
    (fast_spec (fun {_} => seg_start) (fun {_} => seg_split2) (fun {_} => seg_triv) hNt
      (fun {_} => seg_finish) d (by omega) ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra)

/-- **`t3_refine`'s contract** at `0x4098c0`, from the old `refine`'s at `0x407d10` (the entry
guard's fallback when naugraph.c's work blocks are too small, `GuardOk` false). -/
theorem dense_t3_refine_spec (d : Nat)
    (hd : 280 ≤ d) {n : Nat} (ctx : Ctx n) (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat)
    (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hold : RefineContract (Int64.ofInt oldRefineA) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra) :
    RefineContract (Int64.ofInt 0x4098c0) d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra :=
  dense_t3_refine_spec_of (fun {_} => seg_nt) d hd ctx g gw M pl pp level pnc pcnt pact pcode
    lab ptn active numcells dnSz dn R ra hold

end Track3.Refine
