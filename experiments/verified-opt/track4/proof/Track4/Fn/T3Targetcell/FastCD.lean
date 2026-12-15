import Track4.Fn.T3Targetcell.FastD
import Track4.Fn.T3Targetcell.Exit
import Track4.Fn.T3Targetcell.PureMain

/-!
# `t3_targetcell`'s fast path in the dense image (Tier C; iteration 11)

`tc_fastD`: FastC's `tc_fast` from the dense-image interface `SegFastDW` (`SegFastD` with
`FxW`) instead of `SegFastW` for `t3tcProg`: the fast path's run is a run of the dense image
directly (it passes through `t3_tcR`), at `tA kFast` for `L56` (`a56`, `t3tc_fast`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (ProcSpec lift)
open Track4.Dense (denseImage denseImage_exe denseProg chunk056 chunk056_layout)
open Track4.NautyState (TArgs)
open Std.ExtHashMap
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

/-- **The fast path's interface in the dense image, with `FxW`.** -/
def SegFastDW : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (res : Nat) (s' : St),
    FxW P → AtE t P s fr d → MapE P d → run P.par s = some (res, s') →
    Eventually (step1 denseProg.toExecutable) (Done t P res) ⟨d, @tA L56 kFast⟩

/-- **The fast path at `0x40a178`** meets `FastContract`, given the segment interface. -/
theorem tc_fastD (hF : SegFastDW) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64) :
    FastContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
      (Int64.ofInt 0x40a178) := by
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
  have key := hF t P s fr t _ s' hx hat hmap hrun
  rw [a56] at key
  refine lift (img := denseImage) (Q := fun st => st.pc = ra ∧ _) ?_
    fun _ ⟨hpc, hpost⟩ => .done _ ⟨rfl, hpc, rfl, hpost⟩
  rw [denseImage_exe, ← t3tc_fast]
  refine eventually_weaken _ _ _ _ ?_ key
  rintro ⟨d, pc⟩ hD
  refine ⟨hD.pc, ⟨hD.rsp, hD.df, hD.saved, ?_⟩, hD.rax⟩
  obtain ⟨s2, fr2, hm2⟩ := hD.mem
  exact tc_exit rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t.regs.rsp.toBitVec
    nb vH vM vN hd1 hd2 hok hdf' hvH hvM hvN hrows hpart s2 fr2 d.dmem hm2

end Track3.Targetcell
