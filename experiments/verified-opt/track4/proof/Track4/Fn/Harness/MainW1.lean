import Track4.Fn.Harness.MainV

/-!
# `main` (chunk 0): from `densenauty`'s return to `main`'s return, with `MainPost`

* `cell8_lo`, `ret_owned`, `statsR_tiles`, `stats_owned`, `ret_reserve`, `frame_done`: the
  frame given back as `Owned 8 ⋆ Reserve (mainStack n)` at `main`'s entry `rsp = sp + 232`.
* `sep_exL'`, `sep_exR'`, `sep_pureL'`, `sep_pureR'`: existential and pure parts pulled out of
  a separating conjunction.
* `out_all`: everything written is `decimalLines (expected G)` (`dnOut_expected`).
* `fin184`: `out_mid`, `out_tail`, and `main`'s postcondition.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start Track4.Fn.Harness.Entry
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit
open NautyVerified.Statement
open Track4.Search
open NautyVerified.Spec (SetRep)

theorem toBytes8_split (v : Int) :
    Int.toBytes 8 v = Int.toBytes 4 v ++ Int.toBytes 4 (v / 256 / 256 / 256 / 256) := rfl

/-- The low half of an 8-byte cell. -/
theorem cell8_lo {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell 8 a v ⋆ F) : m =⋆ cell 4 a v ⋆ (Owned 4 (a + 4) ⋆ F) := by
  unfold cell at h
  rw [toBytes8_split, eqAt_append _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length,
    sep_assoc] at h
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length 4 _, h⟩)
    (fun _ h => h) h) h

theorem ret_owned {ra : Int64} {a : BitVec 64} {m : Mem 64} (h : RetCell ra a m) : Owned 8 a m :=
  ⟨_, Int.toBytes_length 8 _, h⟩

theorem statsR_tiles (sb : BitVec 64) : (statsR sb).tiles (statsR sb).all sb = true := by
  simp only [Region.tiles, statsR, StatsF.all, StatsF.width, StatsF.off, Bool.and_eq_true,
    beq_iff_eq, BitVec.add_assoc]
  simp

theorem stats_owned {sb : BitVec 64} {b : StatsF → Int} {m : Mem 64} (h : (statsR sb).At b m) :
    Owned 88 sb m := by
  unfold Region.At at h
  rw [region_cells_bytes _ b _ sb (statsR_tiles sb) (by rw [← Region.size, statsR_size]; omega)] at h
  exact ⟨_, by rw [flatMap_toBytes_length, ← Region.size, statsR_size], h⟩

theorem ret_reserve (sp : BitVec 64) (n : Nat) (hn : n ≤ 65536) :
    Reserve (mainStack n) (sp + 232) = Owned 8 (sp + 232 - 8) ⋆ (Owned 8 (sp + 232 - 16) ⋆
      (Owned 8 (sp + 232 - 24) ⋆ (Owned 8 (sp + 232 - 32) ⋆ (Owned 8 (sp + 232 - 40) ⋆
      (Owned 8 (sp + 232 - 48) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 4 sp ⋆ (Owned 4 (sp + 4) ⋆
      (Owned 8 (sp + 8) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 8 (sp + 24) ⋆ (Owned 8 (sp + 32) ⋆
      (Owned 4 (sp + 40) ⋆ (Owned 4 (sp + 44) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆
      (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ (Owned 88 (sp + 80) ⋆ (Owned 16 (sp + 168) ⋆
      (Owned 40 (sp - 48) ⋆ Reserve (mainStack n - 280) (sp - 48)))))))))))))))))))))) := by
  rw [main_stack_split (sp + 232) n hn, show sp + 232 - 240 = sp - 8 by bv_omega,
    show sp + 232 - 232 = sp by bv_omega, frame_split, o32_split, o136_split,
    show Owned 8 sp = Owned 4 sp ⋆ Owned 4 (sp + 4) by
      rw [show (8 : Nat) = 4 + 4 from rfl, Owned.split 4 4 sp (by omega)]; rfl]
  have hlo : Reserve (mainStack n - 240) (sp - 8) =
      Owned 40 (sp - 48) ⋆ Reserve (mainStack n - 280) (sp - 48) := low_out n sp hn
  rw [hlo]
  ac_rfl

theorem i64_words (cw : Nat → BitVec 64) (i : Nat) : i64 (words cw i) = words cw i := by
  simp [i64, words, BitVec.ofInt_toInt]

theorem M_sw {n : Nat} (hn : 0 < n) : (n - 1) / 64 + 1 = setwordsNeeded n := by
  unfold setwordsNeeded; omega

/-- The whole output of `main`. -/
theorem out_all {n k : Nat} (G : Hex.GraphIso.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (cw : Nat → BitVec 64) (fr : StatsF → Int)
    (hcw : ∀ v < n, SetRep (fun w => cw (((n - 1) / 64 + 1) * v + w)) ((n - 1) / 64 + 1)
      (Hex.GraphIso.Nauty.updatecan ⟨Hex.GraphIso.Nauty.rowsOf G⟩ (rootRes G).2.canong
        (rootRes G).2.canonlab (rootRes G).2.samerows)[v]!) :
    [] ++ decimalLines (emWords (ctxOf G) true 1 (rootCells G) (rootSt G)) ++
      decimalLines (midOut n ((n - 1) / 64 + 1) (arrInt (rootRes G).2.canonlab)
        (arrInt (rootRes G).2.orbits) (words cw)) ++
      decimalLines (5 :: statOut (statsOf (rootRes G).2 false fr)) =
    decimalLines (expected G) := by
  rw [M_sw hn] at hcw ⊢
  rw [← dnOut_expected G hn hmax cw hcw]
  simp only [mainOut, mainTail, midOut, statOut, statsOf, decimalLines, List.flatMap_append,
    List.nil_append, List.append_assoc, i64_words]
  rfl

theorem sep_exL' {α : Sort _} (P : α → Mem 64 → Prop) (R : Mem 64 → Prop) :
    ((fun m => ∃ x, P x m) ⋆ R) = fun m => ∃ x, (P x ⋆ R) m := by
  funext m; apply propext; exact Track4.NautyState.sep_ex

theorem sep_exR' {α : Sort _} (P : α → Mem 64 → Prop) (R : Mem 64 → Prop) :
    (R ⋆ (fun m => ∃ x, P x m)) = fun m => ∃ x, (R ⋆ P x) m := by
  funext m; apply propext; rw [sep_comm, Track4.NautyState.sep_ex]
  exact exists_congr fun x => by rw [sep_comm]

theorem sep_pureL' (p : Prop) (P R : Mem 64 → Prop) :
    ((fun m => p ∧ P m) ⋆ R) = fun m => p ∧ (P ⋆ R) m := by
  funext m; apply propext; exact Track4.NautyState.sep_pure

theorem sep_pureR' (p : Prop) (P R : Mem 64 → Prop) :
    (R ⋆ (fun m => p ∧ P m)) = fun m => p ∧ (R ⋆ P) m := by
  funext m; apply propext; rw [sep_comm, Track4.NautyState.sep_pure, sep_comm]

/-- `main`'s frame at its return: the return slot, the saved registers, the frame slots, the
callees' stack, as `Owned 8 ⋆ Reserve (mainStack n)` at main's entry `rsp = sp + 232`. -/
theorem frame_done {m : Mem 64} {sp : BitVec 64} {n : Nat} (hn : n ≤ 65536) {t0 : MachineData}
    {ra : Int64} {v0 v8 v16 v24 v40 v44 : Int} {b : StatsF → Int} {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra (sp + 232) ⋆ (Saved (sp + 232) t0 ⋆ (Owned 8 (sp - 8) ⋆ (cell 4 sp v0 ⋆
      (Owned 4 (sp + 4) ⋆ (cell 8 (sp + 8) v8 ⋆ (cell 8 (sp + 16) v16 ⋆ (cell 8 (sp + 24) v24 ⋆
      (Owned 8 (sp + 32) ⋆ (cell 4 (sp + 40) v40 ⋆ (cell 4 (sp + 44) v44 ⋆ (Owned 8 (sp + 48) ⋆
      (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ ((statsR (sp + 80)).At b ⋆
      (Owned 16 (sp + 168) ⋆ (Owned 40 (sp - 48) ⋆ (Reserve (mainStack n - 280) (sp - 48) ⋆
      X))))))))))))))))))) :
    m =⋆ Owned 8 (sp + 232) ⋆ (Reserve (mainStack n) (sp + 232) ⋆ X) := by
  unfold Saved at h
  have h' : m =⋆ Owned 8 (sp + 232) ⋆ ((Owned 8 (sp + 232 - 8) ⋆ (Owned 8 (sp + 232 - 16) ⋆
      (Owned 8 (sp + 232 - 24) ⋆ (Owned 8 (sp + 232 - 32) ⋆ (Owned 8 (sp + 232 - 40) ⋆
      Owned 8 (sp + 232 - 48)))))) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 4 sp ⋆
      (Owned 4 (sp + 4) ⋆ (Owned 8 (sp + 8) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 8 (sp + 24) ⋆
      (Owned 8 (sp + 32) ⋆ (Owned 4 (sp + 40) ⋆ (Owned 4 (sp + 44) ⋆ (Owned 8 (sp + 48) ⋆
      (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ (Owned 88 (sp + 80) ⋆
      (Owned 16 (sp + 168) ⋆ (Owned 40 (sp - 48) ⋆ (Reserve (mainStack n - 280) (sp - 48) ⋆
      X)))))))))))))))))) :=
    sep_mono (fun _ h => ret_owned h) (fun _ h =>
      sep_mono (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
        sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
        sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
        sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
        sep_mono (fun _ h => owned_of_cell h) (fun _ h => owned_of_cell h) h) h) h) h) h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
      sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
      sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
      sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => stats_owned h) (fun _ h => h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h
  rw [ret_reserve sp n hn]
  simp only [sep_assoc] at h' ⊢
  exact h'

/-- The rest of `main`'s frame through the `densenauty` call and the output. -/
def FW (n : Nat) (sp : BitVec 64) (t0 : MachineData) (ra : Int64) (Rj : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned 4 (sp + 4) ⋆ (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (Owned 8 (sp + 32) ⋆
  (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆
  (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ (Owned 16 (sp + 168) ⋆ (Saved (sp + 232) t0 ⋆
  (RetCell ra (sp + 232) ⋆ Rj))))))))))

section Fin
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
/-- From `densenauty`'s return (`addrOf 184`) to `main`'s return: the output and the epilogue,
with `main`'s postcondition. -/
theorem fin184 {n k : Nat} (G : Hex.GraphIso.Colored n k) (hn0 : 0 < n) (hmax : n ≤ maxN)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (t0 : MachineData)
    (ht0 : t0.regs.rsp.toBitVec = sp + 232) (ra : Int64) (p2 p4 p5 p6 : Nat)
    (hp2 : p2 + 4 * n ≤ 2 ^ 47) (hp4 : p4 + 4 * n ≤ 2 ^ 47)
    (hp6 : p6 + 8 * (((n - 1) / 64 + 1) * n) ≤ 2 ^ 47)
    (gw : Nat → BitVec 64) (Rj : Mem 64 → Prop) (os0 os : OS) (s : MachineData)
    (hsp : s.regs.rsp.toBitVec = sp - 32) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (Reserve (mainStack n - 280) (sp - 48) ⋆
      (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆
      (cell 4 (sp + 40) (((n - 1) / 64 + 1 : Nat) : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆
      (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      DnOut G (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 80)
        (BitVec.ofNat 64 p6) ((n - 1) / 64 + 1) os.out [] (Heap ⋆ (Junk ⋆ FW n sp t0 ra Rj)))))))))))) :
    Eventually (Proc.step denseImage)
      (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ MainPost G ra os0 t0 σ.os σ.m.data)
      ⟨⟨s, chunk000.toExecutable.addrOf 184⟩, os, none⟩ := by
  have hn : n ≤ 65536 := hmax
  have hnM := nM_le hn
  generalize hMd : (n - 1) / 64 + 1 = M at hm hp6
  have hM0 : 0 < M := by omega
  have hMn : M * n < 2 ^ 31 := by rw [← hMd, Nat.mul_comm]; omega
  unfold DnOut CanongAt StatsAt at hm
  simp only [sep_exL', sep_exR', sep_pureL', sep_pureR'] at hm
  obtain ⟨fr, cw, hcw, hm⟩ := hm
  unfold FW at hm
  generalize hOP : OptsAt (ptr dummyfileA) = OP at hm
  generalize hGA : GraphAt (BitVec.ofNat 64 p5) M gw (Hex.GraphIso.Nauty.rowsOf G) = GA at hm
  generalize hST : (statsR (sp + 80)).At (statsOf (rootRes G).snd false fr) = ST at hm
  generalize hSV : Saved (sp + 232) t0 = SV at hm
  generalize hO0 : [] ++ decimalLines (emWords (ctxOf G) true 1 (rootCells G) (rootSt G)) = O0 at hm
  have hm1 : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O0 ⋆
      MidFr sp n M p2 p4 p6 (arrInt (rootRes G).snd.canonlab) (arrInt (rootRes G).snd.orbits)
        (words cw) (Reserve (mainStack n - 280) (sp - 48) ⋆ (OP ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
        (GA ⋆ (ST ⋆ (Heap ⋆ (Junk ⋆ (Owned 4 (sp + 4) ⋆ (Owned 8 (sp + 32) ⋆
        (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆
        (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ (Owned 16 (sp + 168) ⋆ (SV ⋆
        (RetCell ra (sp + 232) ⋆ Rj)))))))))))))))))))) := by
    unfold MidFr; exact sep_eqv (by ac_rfl) hm
  clear hm
  refine out_mid sp hal n M p2 p4 p6 _ _ _ O0 _ os s hn0 hM0 hMn (by omega) (by omega) (by omega)
    hsp hdf htt hbx hm1 ?_
  intro os1 s1 hsp1 hdf1 hm2 htt1
  unfold MidFr at hm2
  generalize hO1 : O0 ++ decimalLines (midOut n M (arrInt (rootRes G).snd.canonlab)
    (arrInt (rootRes G).snd.orbits) (words cw)) = O1 at hm2
  have hm3 : s1.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os1.out O1 ⋆
      (ST ⋆ (SV ⋆ (RetCell ra (sp + 232) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (arrInt (rootRes G).snd.canonlab) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p4) (arrInt (rootRes G).snd.orbits) n ⋆
      (CellsAt 8 (BitVec.ofNat 64 p6) (words cw) (M * n) ⋆
      (OP ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (GA ⋆ (Heap ⋆ (Junk ⋆ (Rj ⋆
      (cell 4 sp (n : Int) ⋆ (Owned 4 (sp + 4) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆
      (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (Owned 8 (sp + 32) ⋆
      (cell 4 (sp + 40) (M : Int) ⋆ (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆ (Owned 8 (sp + 48) ⋆
      (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ (Owned 16 (sp + 168) ⋆
      (Reserve (mainStack n - 280) (sp - 48)))))))))))))))))))))))))))))) :=
    sep_eqv (by ac_rfl) hm2
  clear hm2
  subst hST hSV
  refine out_tail sp hal t0 ra _ O1 _ os1 s1 hsp1 hdf1 htt1 hm3 ?_
  intro os2 s2 hsp2 hdf2 hsav hrax hm4
  have hout : O1 ++ decimalLines (5 :: statOut (statsOf (rootRes G).snd false fr)) =
      decimalLines (expected G) := by
    subst hO1 hO0 hMd; exact out_all G hn0 hmax cw fr hcw
  rw [hout] at hm4
  generalize hST : (statsR (sp + 80)).At (statsOf (rootRes G).snd false fr) = ST at hm4
  generalize hSV : Saved (sp + 232) t0 = SV at hm4
  generalize hOS : OutState os2.out (decimalLines (expected G)) = OS at hm4
  have h5 : s2.dmem =⋆ RetCell ra (sp + 232) ⋆ (SV ⋆ (Owned 8 (sp - 8) ⋆ (cell 4 sp (n : Int) ⋆
      (Owned 4 (sp + 4) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆
      (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆
      (Owned 8 (sp + 32) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆
      (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ (ST ⋆
      (Owned 16 (sp + 168) ⋆ (Owned 40 (sp - 48) ⋆ (Reserve (mainStack n - 280) (sp - 48) ⋆
      (OS ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (arrInt (rootRes G).snd.canonlab) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p4) (arrInt (rootRes G).snd.orbits) n ⋆
      (CellsAt 8 (BitVec.ofNat 64 p6) (words cw) (M * n) ⋆
      (OP ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (GA ⋆ (Heap ⋆ (Junk ⋆ Rj)))))))))))))))))))))))))))) :=
    sep_eqv (by ac_rfl) hm4
  clear hm4
  subst hST hSV
  have h6 := frame_done hn h5
  subst hOS
  refine .done _ ⟨rfl, rfl, ⟨?_, hdf2, hsav, ?_⟩, hrax⟩
  · show s2.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8
    rw [hsp2, ht0]; bv_omega
  · show s2.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆ (Reserve (mainStack n) t0.regs.rsp.toBitVec ⋆
      (OutState os2.out (decimalLines (expected G)) ⋆ Junk))
    rw [ht0]
    exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => h) (fun _ _ => trivial) h) h) h6

end Fin
end Track4.Fn.Harness.Main
