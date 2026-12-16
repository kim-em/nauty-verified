import Track4.Fn.T3Targetcell.Contract
import Track4.Fn.T3Targetcell.TcRPs
import Track4.Fn.T3Targetcell.TcRTp1
import Track4.Fn.T3Targetcell.TcRWs
import Track4.Fn.T3Targetcell.TcRW1w
import Track4.Fn.T3Targetcell.TcRWvPure
import Track4.Fn.T3Targetcell.TcRWv2

/-!
# `TcROk` from its proved segments (iteration 11)

`TSegPs`, `TSegWs`, `TSegW1w` are proved (`TcRPs`, `TcRWs`, `TcRW1w`), and iteration 16's `t3_tp1`
`TSegT` (`TcRTp1`, in place of the old `TSegP1`); `TSegWv`
is proved in `TcRWv2` (`tsegWv_ok`, with its model fact `wv_model` from `TcRWvPure`). Hence
`tcROk` and the closed form `dense_t3_targetcell_spec'` at `0x40a140`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.NautyState (targetcellContractAt)
open Hex.GraphIso.Nauty (VSet)

theorem tcROk_of (hWv : ∀ [WellFormedLayout t3tcRProg], TSegWv) : TcROk :=
  ⟨tsegPs_ok, tsegT_ok, tsegWs_ok, tsegW1w_ok, hWv⟩

/-- The closed form modulo `TSegWv` only. -/
theorem dense_t3_targetcell_spec_Wv (hfx : ∀ P, FxW P → Fx P)
    (hWv : ∀ [WellFormedLayout t3tcRProg], TSegWv) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra) :
    targetcellContractAt (Int64.ofInt 0x40a140) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  dense_t3_targetcell_spec_tcR hfx (tcROk_of hWv) rows g gw lab ptn labv ptnv level tcLevel hint M
    dnSz dn R ra hold

/-- All of iteration 11's new segments. -/
theorem tcROk : TcROk := tcROk_of tsegWv_ok

/-- `t3_targetcell` (dense image, at `0x40a140`) meets the targetcell contract, given the old
routine does. -/
theorem dense_t3_targetcell_spec' (hfx : ∀ P, FxW P → Fx P) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra) :
    targetcellContractAt (Int64.ofInt 0x40a140) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  dense_t3_targetcell_spec_Wv hfx tsegWv_ok rows g gw lab ptn labv ptnv level tcLevel hint M
    dnSz dn R ra hold

end Track3.Targetcell
