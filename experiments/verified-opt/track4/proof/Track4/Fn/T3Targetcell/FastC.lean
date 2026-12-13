import Track4.Fn.T3Targetcell.ContractGuard
import Track4.Fn.T3Targetcell.Exit
import Track4.Fn.T3Targetcell.PureMain

/-!
# `t3_targetcell`'s fast path in the dense image (Tier C)

`tc_fast`: `FastContract … (Int64.ofInt 0x40a038)` (the contract's pre with the guard's
`GuardMem` and `FastRegs`, the contract's post) from the fast path's segment interface
`SegFastW` (the literal program from `kFast`), transported to the dense image by
`chunk056_eq`/`chunk056_eventually'` and `t3tc_fast`, with the entry (`tc_mem`, `tc_fx`), TM's
`run_targetcell` (the model's result is HexGraphIso's `targetcell`) and the exit (`tc_exit`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (ProcSpec lift)
open Track4.Dense (denseImage denseImage_exe chunk056 chunk056_layout chunk056_eventually')
open Track4.NautyState (TArgs)
open Std.ExtHashMap
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

/-- **The fast path at `0x40a038`** meets `FastContract`, given the segment interface. -/
theorem tc_fast (hF : ∀ [WellFormedLayout t3tcProg], SegFastW) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64) :
    FastContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
      (Int64.ofInt 0x40a038) := by
  intro os t ⟨hpre, hgm, hfr⟩
  obtain ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, -, -, hP⟩ := hpre
  have hn : n < 2 ^ 30 := by have := hP.nlt; omega
  obtain ⟨hrows, hpart, nb, vH, vM, vN, wp, bk, ws, fr, hd1, hd2, hok, hdf', hvH, hvM, hvN,
      hbody⟩ :=
    tc_mem rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t.regs.rsp.toBitVec
      t.dmem hP.n0 hn hP.M0 hm hgm
  let P := tP n M level tcLevel hint t.regs.rsp.toBitVec ra g gw lab ptn labv ptnv nb vH vM vN R
  let s := tS wp bk ws
  have hx : FxW P := tc_fx g gw lab ptn labv ptnv level tcLevel hint M R ra t.regs.rsp.toBitVec
    nb vH vM vN hP hpart hok hdf' hal hvH hvM hvN
  have hat : AtE t P s fr t := ⟨rfl, hdf, rfl, hbody, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hmap : MapE P t := ⟨hrdi, hrsi, hrdx, hrcx, hr8, hfr.1, hfr.2⟩
  obtain ⟨s', hrun⟩ := run_targetcell rows labv ptnv P.par s hpart hP rfl rfl rfl rfl rfl
    hrows (fun _ _ => rfl) (fun _ _ => rfl)
  have key : ∀ q : Program, q = t3tcProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (Done t P (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint))
        ⟨t, q.toExecutable.addrOf 9⟩ := by
    intro q hq; subst hq; intro _
    exact hF t P s fr t _ s' hx hat hmap hrun
  refine lift (img := denseImage) (Q := fun st => st.pc = ra ∧ _) ?_
    fun _ ⟨hpc, hpost⟩ => .done _ ⟨rfl, hpc, rfl, hpost⟩
  rw [denseImage_exe, ← t3tc_fast]
  refine eventually_weaken _ _ _ _ ?_
    (chunk056_eventually' (@key chunk056 chunk056_eq chunk056_layout))
  rintro ⟨d, pc⟩ hD
  refine ⟨hD.pc, ⟨hD.rsp, hD.df, hD.saved, ?_⟩, hD.rax⟩
  obtain ⟨s2, fr2, hm2⟩ := hD.mem
  exact tc_exit rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t.regs.rsp.toBitVec
    nb vH vM vN hd1 hd2 hok hdf' hvH hvM hvN hrows hpart s2 fr2 d.dmem hm2

end Track3.Targetcell
