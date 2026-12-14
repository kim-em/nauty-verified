import Track4.Sp.Fn.T3Targetcell.Guard
import Track4.Sp.Fn.T3Targetcell.Exit
import Track4.Sp.Fn.T3Targetcell.Fast
import Track4.Sp.Fn.T3Targetcell.SegHF
import Track4.Sp.Fn.T3Targetcell.SegTail
import Track4.Sp.Fn.T3Targetcell.SegChead
import Track4.Sp.Fn.T3Targetcell.SegN0
import Track4.Sp.Fn.T3Targetcell.SegN
import Track4.Sp.Fn.T3Targetcell.SegFlush
import Track4.Sp.Fn.T3Targetcell.SegK
import Track4.Sp.Fn.T3Targetcell.SegPro
import Track4.Sp.Fn.TargetcellSg

/-!
# `t3s_targetcell` meets `TargetcellSgC` at `0x40d730` (composition, agent SC)

* `t3s_fast`: `FastContract … t3sFast` (the contract's pre with the guard's `GuardMemS` and
  `FastRegs`, its post) from the fast path's interface `SegFast'` (the literal program from
  `kH`), transported to the sparse image by `chunk070_eq`/`chunk070_eventually'`, with the entry
  (`sc_mem`, `sc_fx`, `sc_inputs`), SM's `run_targetcell` and the exit (`sc_exit`);
* `sparse_t3s_targetcell_of_segs`: `T3sTargetcellSpec` from the proved segments and the three
  still open (`SegS`, `SegScannedSC` = ST2's `SegScanned'`, `SegZ`).
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (ProcSpec lift)
open Track4.Sparse (sparseImage sparseImage_exe chunk070 chunk070_layout chunk070_eventually')
open Track4.SparseDispatch
open Std.ExtHashMap
open Hex.GraphIso.Nauty.Sparse (Graph)

set_option maxRecDepth 100000

section
variable {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64)
  (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int)
  (R : Mem 64 → Prop) (ra : Int64)

/-- **The fast path at H** meets `FastContract`, given the segment interface. -/
theorem t3s_fast (hF : ∀ [WellFormedLayout t3sProg], SegFast') :
    FastContract G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t3sFast := by
  intro os t ⟨hpre, hgm, hfr⟩
  obtain ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hb⟩ := hpre
  obtain ⟨hsb, hpart, b, vH, vM, vN, w1, w2, w3, w4, fr, hd1, hd2, hok, hw3, h16, hvH, hvM, hvN,
      hbody⟩ :=
    sc_mem G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t.regs.rsp.toBitVec t.dmem
      hb.n0 hm hgm
  have hx := sc_fx G sg L lab ptn labv ptnv level tcLevel hint M R ra t.regs.rsp.toBitVec b vH vM
    vN hb hpart hsb hok hal hvH hvM hvN
  have hIn := sc_inputs G sg L lab ptn labv ptnv level tcLevel hint M R ra t.regs.rsp.toBitVec b
    vH vM vN hb hpart
  have hat : AtE t (sP G M level tcLevel hint t.regs.rsp.toBitVec ra sg L lab ptn labv ptnv b vH vM
      vN R) ⟨w1, w2, w3, w4⟩ fr t :=
    ⟨rfl, hdf, rfl, hbody, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hmap : MapE (sP G M level tcLevel hint t.regs.rsp.toBitVec ra sg L lab ptn labv ptnv b vH vM
      vN R) t := ⟨hrdi, hrsi, hrdx, hrcx, hr8, hfr⟩
  obtain ⟨s', hrun, hk3⟩ := run_targetcell G labv ptnv
    (sP G M level tcLevel hint t.regs.rsp.toBitVec ra sg L lab ptn labv ptnv b vH vM vN R).par
    ⟨w1, w2, w3, w4⟩ hpart hb rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have key : ∀ q : Program, q = t3sProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (Done t (sP G M level tcLevel hint t.regs.rsp.toBitVec ra sg L lab ptn labv ptnv b vH vM
          vN R) ((Hex.GraphIso.Nauty.Sparse.targetcell (Graph.ofGraph G) labv ptnv level tcLevel
            hint : Nat) : Int) s')
        ⟨t, q.toExecutable.addrOf kH⟩ := by
    intro q hq; subst hq; intro _
    exact hF G labv ptnv level t _ _ fr t _ s' hIn hx hat hmap hrun
  refine lift (img := sparseImage) (Q := fun st => st.pc = ra ∧ _) ?_
    fun _ ⟨hpc, hpost⟩ => .done _ ⟨rfl, hpc, rfl, hpost⟩
  rw [sparseImage_exe]
  refine eventually_weaken _ _ _ _ ?_
    (chunk070_eventually' (@key chunk070 chunk070_eq chunk070_layout))
  rintro ⟨d, pc⟩ hD
  refine ⟨hD.pc, ⟨hD.rsp, hD.df, hD.saved, ?_⟩, ?_⟩
  · obtain ⟨fr2, hm2⟩ := hD.mem
    refine sc_exit G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t.regs.rsp.toBitVec b
      vH vM vN hd1 hd2 hok h16 hvH hvM hvN hsb hpart s' fr2 d.dmem (fun i hi => ?_) hm2
    have hn := hb.nlt
    rcases hk3 i with e | e
    · rw [e]; exact hw3 i hi
    · constructor <;> omega
  · rw [hD.rax, BitVec.ofInt_natCast]

/-- **`T3sTargetcellSpec` from the segment interface** `SegFast'`. -/
theorem sparse_t3s_targetcell_of_fast (hF : ∀ [WellFormedLayout t3sProg], SegFast') :
    T3sTargetcellSpec := by
  intro n G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra hold
  exact t3s_contract_of_fast G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra hold
    (t3s_fast G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra hF)

end

/-- **`SegFast'` from the segments**, with the three of the scan still open (`SegS`,
`SegScannedSC`, `SegZ`). -/
theorem segFast'_of_scan [WellFormedLayout t3sProg] (hS : SegS) (hScd : SegScannedSC)
    (hZ : SegZ) : SegFast' :=
  segFast'_of segH_ok segHno_ok segF_ok segPro_ok
    (segBody'_of hS hScd hZ
      (segC'_of (segCell_of segChead_ok segN0_ok segFirst_ok' segN_ok segFlush_ok segK0_ok
        segK_ok segCmp_ok segCnext_ok))
      segBest_ok segRet_ok)

/-- **`t3s_targetcell`'s obligation**, from the three scan segments still open. -/
theorem sparse_t3s_targetcell_of_segs (hS : ∀ [WellFormedLayout t3sProg], SegS)
    (hScd : ∀ [WellFormedLayout t3sProg], SegScannedSC)
    (hZ : ∀ [WellFormedLayout t3sProg], SegZ) : T3sTargetcellSpec :=
  sparse_t3s_targetcell_of_fast fun {_} => segFast'_of_scan hS hScd hZ

end Track3.SpTargetcell
