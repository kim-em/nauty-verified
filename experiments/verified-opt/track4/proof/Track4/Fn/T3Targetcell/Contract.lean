import Track4.Fn.T3Targetcell.FastC
import Track4.Fn.T3Targetcell.ContractFast
import Track4.Fn.T3Targetcell.SegH
import Track4.Fn.T3Targetcell.SegF
import Track4.Fn.T3Targetcell.SegSPro
import Track4.Fn.T3Targetcell.SegI
import Track4.Fn.T3Targetcell.SegR
import Track4.Fn.T3Targetcell.SegW1
import Track4.Fn.T3Targetcell.SegW2
import Track4.Fn.T3Targetcell.SegW3
import Track4.Fn.T3Targetcell.SegW4
import Track4.Fn.T3Targetcell.SegA
import Track4.Fn.T3Targetcell.SegRet
import Track4.Fn.T3Targetcell.StartsOk

/-!
# `t3_targetcell`'s contract at its dispatch slot (Tier C, the top)

`dense_t3_targetcell_spec`: `targetcellContractAt` at `0x40a040` (the slot value `targetcellA`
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

/-- The segment facts `seg_fast_of'` consumes (all proved: `segsOk`). -/
structure SegsOk : Prop where
  hst : StartsOk
  hH : ∀ [WellFormedLayout t3tcProg], SegH
  hHno : ∀ [WellFormedLayout t3tcProg], SegHno
  hF : ∀ [WellFormedLayout t3tcProg], SegF
  hPro : ∀ [WellFormedLayout t3tcProg], SegPro
  hS : ∀ [WellFormedLayout t3tcProg], SegS'
  hSdone : ∀ [WellFormedLayout t3tcProg], SegSdone'
  hI : ∀ [WellFormedLayout t3tcProg], SegI
  hR : ∀ [WellFormedLayout t3tcProg], SegR
  hA : ∀ [WellFormedLayout t3tcProg], SegA
  hRet : ∀ [WellFormedLayout t3tcProg], SegRet

/-- **Every segment, proved** (KA, KB, KC, KD, TM). -/
theorem segsOk : SegsOk :=
  ⟨startsOk_ok, segH_ok, segHno_ok, segF_ok, segPro_ok, segS'_ok, segSdone'_ok, segI_ok,
    segR_of segW1_ok segW2_ok segW3_ok segW4_ok, segA_ok, segRet_ok⟩

/-- `SegFastW` from the segments and `FxW → Fx`. -/
theorem segFastW_of (hfx : ∀ P, FxW P → Fx P) (hS : SegsOk) [WellFormedLayout t3tcProg] :
    SegFastW := fun t P s fr d res s' hw =>
  seg_fast_of' hS.hst hS.hH hS.hHno hS.hF hS.hPro hS.hS hS.hSdone hS.hI hS.hR hS.hA hS.hRet
    t P s fr d res s' (hfx P hw)

/-- **`t3_targetcell` meets `targetcellContractAt` at `0x40a040`**, from the fast path's
interface `SegFastW` and the old `targetcell`'s contract. -/
theorem dense_t3_targetcell_spec_of (hF : ∀ [WellFormedLayout t3tcProg], SegFastW) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra) :
    targetcellContractAt (Int64.ofInt 0x40a040) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  t3tc_contract_of_fast rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra hold
    (tc_fast hF rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)

/-- **`t3_targetcell` meets `targetcellContractAt` at `0x40a040`** (`targetcellA` after the
switch), from the segments `hS`, `hfx` (see the module doc) and the old `targetcell`'s contract. -/
theorem dense_t3_targetcell_spec (hfx : ∀ P, FxW P → Fx P) (hS : SegsOk) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra) :
    targetcellContractAt (Int64.ofInt 0x40a040) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  dense_t3_targetcell_spec_of (fun {_} => segFastW_of hfx hS) rows g gw lab ptn labv ptnv level
    tcLevel hint M dnSz dn R ra hold

/-- **The closed form**: only `hfx` is left (it holds once `Fx` loses `bG`, `bL`, `bP`;
TK1-contract.md §2). -/
theorem dense_t3_targetcell_spec' (hfx : ∀ P, FxW P → Fx P) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra) :
    targetcellContractAt (Int64.ofInt 0x40a040) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  dense_t3_targetcell_spec hfx segsOk rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R
    ra hold

end Track3.Targetcell
