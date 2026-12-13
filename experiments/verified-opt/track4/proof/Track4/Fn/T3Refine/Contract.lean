import Track4.Fn.T3Refine.Fast
import Track4.Fn.T3Refine.Init
import Track4.Fn.T3Refine.Finish
import Track4.Fn.T3Refine.TrivCell
import Track4.Fn.T3Refine.NtPass

/-!
# `t3_refine` meets `RefineContract` (Tier C)

`dense_t3_refine_spec_of`: at `0x4098c0` (`t3_refine`'s entry) `RefineContract` holds, given the
old `refine`'s contract at `0x407d10` (`hold`, the guard's fallback) and the splitter-end segment
`SegSplit2E`. The guard is `dense_guard`, the fast path `fast_spec` with the proved segments
`seg_startE`, `seg_trivE`, `seg_ntE`, `seg_finish`. `dense_t3_refine_spec` closes `SegSplit2E`
with `seg_split2E` (Split2.lean).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.RefineC (RefineContract)
open Hex.GraphIso.Nauty (VSet Ctx)

/-- **`t3_refine`'s contract**, from the old `refine`'s and `SegSplit2E`. -/
theorem dense_t3_refine_spec_of (hSplit : ∀ [WellFormedLayout t3Prog], SegSplit2E) (d : Nat)
    (hd : 280 ≤ d) {n : Nat} (ctx : Ctx n) (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat)
    (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hold : RefineContract (Int64.ofInt oldRefineA) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra) :
    RefineContract (Int64.ofInt 0x4098c0) d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra :=
  t3_contract_of_fast d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn
    R ra hold
    (fast_spec (fun {_} => seg_startE) hSplit (fun {_} => seg_trivE) (fun {_} => seg_ntE)
      (fun {_} => seg_finish) d (by omega) ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra)

/- The final theorem, once Split2.lean's `seg_split2E` builds again: add
`import Track4.Fn.T3Refine.Split2` above and uncomment.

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
  dense_t3_refine_spec_of (fun {_} => seg_split2E) d hd ctx g gw M pl pp level pnc pcnt pact pcode
    lab ptn active numcells dnSz dn R ra hold
-/

end Track3.Refine
