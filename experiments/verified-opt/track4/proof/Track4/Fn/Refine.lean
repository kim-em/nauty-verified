import Track4.Fn.Refine.Main
import Track4.Fn.Refine.Prologue
import Track4.Fn.Refine.PickSeg
import Track4.Fn.Refine.Step
import Track4.Fn.Refine.Trivial
import Track4.Fn.Refine.Nontriv

/-!
# `refine` (naugraph.c, general `m`)

The dense ELF's `refine` (chunk048, `0x407d10`) meets `RefineC.RefineContract`: from
`initSt lab ptn active numcells` to HexGraphIso's `refine ctx level lab ptn active numcells`,
with `invarproc` NULL. The parts are in `Track4/Fn/Refine/`:

* `Prologue*`: the pushes, the frame, the three DYNALLOC1 blocks (`free`, `nauty_zalloc`);
* `Start`: up to the loop head (or straight to the epilogue when `numcells ≥ n`);
* `Pick*`: the choice of `split1` (`nextelement`);
* `Step*`: `split2` and the trivial/nontrivial test;
* `Trivial*`, `Nontriv*`: the two passes;
* `Loop`: the loop test; `Finish`: the epilogue; `Main`: the induction on the fuel.
-/

namespace Track4.Fn.RefineP

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense
open Hex.GraphIso.Nauty (VSet)

/-- **`refine`'s dense contract.** -/
theorem dense_refine_spec (d : Nat) (hd : 280 ≤ d) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n)
    (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    RefineC.RefineContract denseRefine d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra :=
  mn_contract segPrologue segPick segStep segTrivial segNontrivial d hd ctx g gw M pl pp level
    pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra

end Track4.Fn.RefineP
