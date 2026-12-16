import Track4.Fn.T3Targetcell.FastCD
import Track4.Fn.T3Targetcell.ContractFast
import Track4.Fn.T3Targetcell.FastD
import Track4.Fn.T3Targetcell.SegH
import Track4.Fn.T3Targetcell.SegF
import Track4.Fn.T3Targetcell.SegSPro
import Track4.Fn.T3Targetcell.SegI
import Track4.Fn.T3Targetcell.SegR
import Track4.Fn.T3Targetcell.TcRW1
import Track4.Fn.T3Targetcell.SegW2
import Track4.Fn.T3Targetcell.SegW3
import Track4.Fn.T3Targetcell.SegW4
import Track4.Fn.T3Targetcell.SegA
import Track4.Fn.T3Targetcell.SegRet
import Track4.Fn.T3Targetcell.StartsOk
import Track4.Fn.T3Targetcell.TcsLayout

/-!
# `t3_targetcell`'s contract at its dispatch slot (Tier C, the top)

`dense_t3_targetcell_spec`: `targetcellContractAt` at `0x40a140` (the slot value `targetcellA`
after the switch) from the old `targetcell`'s contract at `0x4091b0` (`hold`, track 4's
`dense_targetcell_spec`), the guard (`dense_tguard`, proved), and the fast path
(`tc_fast` from `SegFastW`, which `seg_fast_of'` gives from the proved segments `segsOk`).

`hfx : ∀ P, FxW P → Fx P`: `Fx` (`State.lean`) also asks that the graph, `lab` and `ptn` end below
`2^47` (`bG`, `bL`, `bP`), which `targetcellContractAt`'s precondition does not give and no
segment proof uses; once those three fields are dropped from `Fx`, `hfx` is
`fun _ h => ⟨h.n0, …, h.bS⟩` (see TK1-contract.md).

Import-cycle rule: this file imports neither `Fn/Targetcell.lean` nor `Fn/Maketargetcell.lean`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.NautyState (targetcellContractAt)
open Hex.GraphIso.Nauty (VSet)

/-- The segment facts `seg_fast_dense` consumes (all proved: `segsOk`; D15-TS: S in the dense
program, `SegSD`, through `t3_tcs`). -/
structure SegsOk : Prop where
  hst : StartsOk
  hH : ∀ [WellFormedLayout t3tcProg], SegH
  hHno : ∀ [WellFormedLayout t3tcProg], SegHno
  hF : ∀ [WellFormedLayout t3tcProg], SegF
  hPro : ∀ [WellFormedLayout t3tcProg], SegPro
  hS : SegSD
  hSdone : ∀ [WellFormedLayout t3tcProg], SegSdone'
  hI : ∀ [WellFormedLayout t3tcProg], SegI
  hA : ∀ [WellFormedLayout t3tcProg], SegA
  hRet : ∀ [WellFormedLayout t3tcProg], SegRet

/-- **Every segment, proved** (KA, KB, KC, KD, TM). -/
theorem segsOk : SegsOk :=
  ⟨startsOk_ok, segH_ok, segHno_ok, segF_ok, segPro_ok, segSD, segSdone'_ok, segI_ok,
    segA_ok, segRet_ok⟩

/-- `SegFastDW` from the segments, `t3_tcR`'s new segments `hT` and `FxW → Fx`. -/
theorem segFastDW_of (hfx : ∀ P, FxW P → Fx P) (hS : SegsOk) (hT : TcROk) : SegFastDW :=
  fun t P s fr d res s' hw =>
    @seg_fast_dense hS.hst (@hS.hH L56) (@hS.hHno L56) (@hS.hF L56) (@hS.hPro L56) hS.hS
      (@hS.hSdone L56) (@hS.hI L56) (segRD_of hT) (@hS.hA L56) (@hS.hRet L56)
      t P s fr d res s' (hfx P hw)

/-- **`t3_targetcell` meets `targetcellContractAt` at `0x40a140`**, from the fast path's
interface `SegFastDW` and the old `targetcell`'s contract. -/
theorem dense_t3_targetcell_spec_of (hF : SegFastDW) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra) :
    targetcellContractAt (Int64.ofInt 0x40a140) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  t3tc_contract_of_fast rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra hold
    (tc_fastD hF rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)

/-- **`t3_targetcell` meets `targetcellContractAt` at `0x40a140`** (`targetcellA` after the
switch), from the segments `hS`, `t3_tcR`'s new segments `hT`, `hfx` (see the module doc) and
the old `targetcell`'s contract. -/
theorem dense_t3_targetcell_spec (hfx : ∀ P, FxW P → Fx P) (hS : SegsOk) (hT : TcROk) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra) :
    targetcellContractAt (Int64.ofInt 0x40a140) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  dense_t3_targetcell_spec_of (segFastDW_of hfx hS hT) rows g gw lab ptn labv ptnv level
    tcLevel hint M dnSz dn R ra hold

/-- **The closed form up to `t3_tcR`'s new segments** (iteration 11): `hfx` and `hT : TcROk`.
Once `TcROk` is proved (`tcROk`), the it10 `dense_t3_targetcell_spec'` is this applied to it. -/
theorem dense_t3_targetcell_spec_tcR (hfx : ∀ P, FxW P → Fx P) (hT : TcROk) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra) :
    targetcellContractAt (Int64.ofInt 0x40a140) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  dense_t3_targetcell_spec hfx segsOk hT rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R
    ra hold

end Track3.Targetcell
