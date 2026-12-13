import Track4.Fn.Harness.MainT

/-!
# `main` (chunk 0): the output after `densenauty`, in the process (idx 184..248)

* `out_mid` (`addrOf 184` to `221`): `nv_write(2)`, the `lab` loop, `nv_write(3)`, the `orbits`
  loop, `nv_write(4)`, the `canong` loop (`midOut`).
* `stcall`: one statistics load and `nv_write`, the `statsblk` kept as `(statsR sb).At b`.
* `out_tail` (`addrOf 221` to the return): `nv_write(5)`, the eight statistics (`statOut`),
  the epilogue.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

/-- The numbers the statistics calls write (idx 223..238), from the `statsblk` values `b`. -/
def statOut (b : StatsF → Int) : List Int :=
  [i32 (b .numorbits), i32 (b .numgenerators), i64 (b .numnodes), i64 (b .numbadleaves),
    i32 (b .maxlevel), i64 (b .tctotal), i64 (b .canupdates), i32 (b .errstatus)]

theorem stat_eq (sp : BitVec 64) (b : StatsF → Int) (f : StatsF) (w : Nat) (off : BitVec 64)
    (hw : StatsF.width f = w) (hoff : sp + 80 + BitVec.ofNat 64 f.off = sp + off) :
    (statsR (sp + 80)).At b =
      Eq ((Int.toBytes w (b f)).At (sp + off)) ⋆ (statsR (sp + 80)).rest b f := by
  rw [(statsR (sp + 80)).focus b f]
  unfold cell
  have h1 : (statsR (sp + 80)).width f = w := hw
  have h2 : (statsR (sp + 80)).addr f = sp + off := hoff
  rw [h1, h2]

section OutU
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
/-- One statistics call: a step1 segment loading member `f` into `rdi`, then `nv_write`. -/
theorem stcall {P : Proc → Prop} (K K2 : Nat) (D : Int64) (w : Nat) (off : BitVec 64)
    (cv : Int → Int) (hcv : ∀ v, -2 ^ 63 ≤ cv v ∧ cv v < 2 ^ 63)
    (hD : chunk000.toExecutable.addrOf K2 + D = denseProg.toExecutable.addrOf 258)
    (seg : ∀ (s : MachineData) (v : Int) (X : Mem 64 → Prop),
      (s.dmem =⋆ Eq ((Int.toBytes w v).At (s.regs.rsp.toBitVec + off)) ⋆
        (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) →
      Eventually (step1 chunk000.toExecutable)
        (fun st => st.pc = chunk000.toExecutable.addrOf K2 + D ∧
          st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
          st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (cv v) ∧
          st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
          (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf K2) (s.regs.rsp.toBitVec - 8) ⋆
            (Eq ((Int.toBytes w v).At (s.regs.rsp.toBitVec + off)) ⋆ X)))
        ⟨s, chunk000.toExecutable.addrOf K⟩)
    (f : StatsF) (hw : StatsF.width f = w) (hoff : ∀ sp : BitVec 64, sp + 80 + BitVec.ofNat 64 f.off = sp + off)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (b : StatsF → Int) (O : List UInt8)
    (F : Mem 64 → Prop) (os : OS) (s : MachineData) (hsp : s.regs.rsp.toBitVec = sp)
    (hdf : s.df = false) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
      ((statsR (sp + 80)).At b ⋆ F))))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os'.out (O ++ decimal (cv (b f)) ++ [10]) ⋆ ((statsR (sp + 80)).At b ⋆ F)))) →
      TT s' →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf K2⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf K⟩, os, none⟩ := by
  rw [stat_eq sp b f w off hw (hoff sp)] at hm
  refine wcall (ret := chunk000.toExecutable.addrOf K2)
    (target := chunk000.toExecutable.addrOf K2 + D) (cv (b f)) O
    (Eq ((Int.toBytes w (b f)).At (sp + off)) ⋆ ((statsR (sp + 80)).rest b f ⋆ F))
    (fun _ => True) hal htt (by rw [hD]; rfl) (hcv _).1 (hcv _).2 ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ Eq ((Int.toBytes w (b f)).At (s.regs.rsp.toBitVec + off)) ⋆
        (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
          ((statsR (sp + 80)).rest b f ⋆ F)))) := by
      rw [hsp]; ecancel
    refine eventually_weaken _ _ _ _ ?_ (seg s (b f) _ hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, -, -, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], trivial, hdi1, by clear hm'; ecancel⟩
  rintro d1 s1 os1 - - hsp1 hdf1 - hm1 htt1
  refine hk os1 s1 hsp1 hdf1 ?_ htt1
  rw [stat_eq sp b f w off hw (hoff sp)]
  ecancel


set_option maxHeartbeats 8000000 in
/-- idx 221..248: `nv_write(5)`, the eight statistics, the epilogue. -/
theorem out_tail {P : Proc → Prop} (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (t0 : MachineData)
    (ra : Int64) (b : StatsF → Int) (O : List UInt8) (F : Mem 64 → Prop) (os : OS) (s : MachineData)
    (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
      ((statsR (sp + 80)).At b ⋆ (Saved (sp + 232) t0 ⋆ (RetCell ra (sp + 232) ⋆ F))))))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp + 240 → s'.df = false →
      SavedRegs t0 s' → s'.regs.rax.toBitVec = 0#64 →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os'.out (O ++ decimalLines (5 :: statOut b)) ⋆
        ((statsR (sp + 80)).At b ⋆ (Saved (sp + 232) t0 ⋆ (RetCell ra (sp + 232) ⋆ F)))))) →
      Eventually (Proc.step denseImage) P ⟨⟨s', ra⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 221⟩, os, none⟩ := by
  refine wcall (ret := chunk000.toExecutable.addrOf 223)
    (target := chunk000.toExecutable.addrOf 223 + 133) 5 O
    ((statsR (sp + 80)).At b ⋆ (Saved (sp + 232) t0 ⋆ (RetCell ra (sp + 232) ⋆ F)))
    (fun _ => True) hal htt (by rw [c0_w223]; rfl) (by decide) (by decide) ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os.out O ⋆ ((statsR (sp + 80)).At b ⋆ (Saved (sp + 232) t0 ⋆
          (RetCell ra (sp + 232) ⋆ F))))) := by
      rw [hsp]; exact hm
    refine eventually_weaken _ _ _ _ ?_ (w221_seg s _ hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, -, -, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], trivial, hdi1, hm1⟩
  rintro - s0 os0 - - hsp0 hdf0 - hm0 htt0
  refine stcall 223 225 123 4 92 i32 i32_bounds c0_w225 st223_seg .numorbits rfl
    (fun sp => by show sp + 80 + BitVec.ofNat 64 12 = sp + 92; bv_omega) sp hal b _ _ os0 s0
    hsp0 hdf0 htt0 hm0 ?_
  intro os1 s1 hsp1 hdf1 hm1 htt1
  refine stcall 225 227 113 4 96 i32 i32_bounds c0_w227 st225_seg .numgenerators rfl
    (fun sp => by show sp + 80 + BitVec.ofNat 64 16 = sp + 96; bv_omega) sp hal b _ _ os1 s1
    hsp1 hdf1 htt1 hm1 ?_
  intro os2 s2 hsp2 hdf2 hm2 htt2
  refine stcall 227 229 103 8 104 i64 i64_bounds c0_w229 st227_seg .numnodes rfl
    (fun sp => by show sp + 80 + BitVec.ofNat 64 24 = sp + 104; bv_omega) sp hal b _ _ os2 s2
    hsp2 hdf2 htt2 hm2 ?_
  intro os3 s3 hsp3 hdf3 hm3 htt3
  refine stcall 229 231 93 8 112 i64 i64_bounds c0_w231 st229_seg .numbadleaves rfl
    (fun sp => by show sp + 80 + BitVec.ofNat 64 32 = sp + 112; bv_omega) sp hal b _ _ os3 s3
    hsp3 hdf3 htt3 hm3 ?_
  intro os4 s4 hsp4 hdf4 hm4 htt4
  refine stcall 231 233 83 4 120 i32 i32_bounds c0_w233 st231_seg .maxlevel rfl
    (fun sp => by show sp + 80 + BitVec.ofNat 64 40 = sp + 120; bv_omega) sp hal b _ _ os4 s4
    hsp4 hdf4 htt4 hm4 ?_
  intro os5 s5 hsp5 hdf5 hm5 htt5
  refine stcall 233 235 70 8 128 i64 i64_bounds c0_w235 st233_seg .tctotal rfl
    (fun sp => by show sp + 80 + BitVec.ofNat 64 48 = sp + 128; bv_omega) sp hal b _ _ os5 s5
    hsp5 hdf5 htt5 hm5 ?_
  intro os6 s6 hsp6 hdf6 hm6 htt6
  refine stcall 235 237 57 8 136 i64 i64_bounds c0_w237 st235_seg .canupdates rfl
    (fun sp => by show sp + 80 + BitVec.ofNat 64 56 = sp + 136; bv_omega) sp hal b _ _ os6 s6
    hsp6 hdf6 htt6 hm6 ?_
  intro os7 s7 hsp7 hdf7 hm7 htt7
  refine stcall 237 239 47 4 100 i32 i32_bounds c0_w239 st237_seg .errstatus rfl
    (fun sp => by show sp + 80 + BitVec.ofNat 64 20 = sp + 100; bv_omega) sp hal b _ _ os7 s7
    hsp7 hdf7 htt7 hm7 ?_
  intro os8 s8 hsp8 hdf8 hm8 htt8
  have hm9 : s8.dmem =⋆ Saved (s8.regs.rsp.toBitVec + 232) t0 ⋆
      (RetCell ra (s8.regs.rsp.toBitVec + 232) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os8.out (O ++ decimalLines (5 :: statOut b)) ⋆ ((statsR (sp + 80)).At b ⋆ F))))) := by
    rw [hsp8]
    have e : O ++ decimalLines (5 :: statOut b) = O ++ decimal 5 ++ [10] ++
        decimal (i32 (b .numorbits)) ++ [10] ++ decimal (i32 (b .numgenerators)) ++ [10] ++
        decimal (i64 (b .numnodes)) ++ [10] ++ decimal (i64 (b .numbadleaves)) ++ [10] ++
        decimal (i32 (b .maxlevel)) ++ [10] ++ decimal (i64 (b .tctotal)) ++ [10] ++
        decimal (i64 (b .canupdates)) ++ [10] ++ decimal (i32 (b .errstatus)) ++ [10] := by
      simp [decimalLines, statOut]
    rw [← e] at hm8
    generalize (statsR (sp + 80)).At b = SA at hm8 ⊢
    generalize Saved (sp + 232) t0 = SV at hm8 ⊢
    generalize RetCell ra (sp + 232) = RC at hm8 ⊢
    generalize OutState os8.out (O ++ decimalLines (5 :: statOut b)) = OS8 at hm8 ⊢
    exact sep_eqv (by ac_rfl) hm8
  have hseg := chunk000_eventually' (epi_seg s8 t0 ra _ hm9)
  rw [← denseImage_exe] at hseg
  refine lift_tt hseg htt8 ?_
  rintro ⟨s9, pc9⟩ ⟨hpc9, hsp9, hdf9, hsav9, hd9, hrax9⟩ -
  simp only at hpc9 hsp9 hdf9 hsav9 hd9 hrax9 ⊢
  rw [hpc9]
  refine hk os8 s9 (by rw [hsp9, hsp8]) (by rw [hdf9, hdf8]) hsav9 hrax9 ?_
  rw [hd9]
  rw [hsp8] at hm9
  generalize (statsR (sp + 80)).At b = SA at hm9 ⊢
  generalize Saved (sp + 232) t0 = SV at hm9 ⊢
  generalize RetCell ra (sp + 232) = RC at hm9 ⊢
  generalize OutState os8.out (O ++ decimalLines (5 :: statOut b)) = OS8 at hm9 ⊢
  exact sep_eqv (by ac_rfl) hm9

/-- `main`'s frame and arrays the output loops read (from `addrOf 184` to `221`). -/
def MidFr (sp : BitVec 64) (n M pl po pc : Nat) (vl vo vc : Nat → Int) (F : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
  (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (cell 8 (sp + 8) (po : Int) ⋆
  (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
  (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F)))))))

/-- The numbers written from `addrOf 184` to `221`: 2 and `lab`, 3 and `orbits`, 4 and the
`M n` words of `canong`. -/
def midOut (n M : Nat) (vl vo vc : Nat → Int) : List Int :=
  (2 :: (List.range n).map (fun i => i32 (vl i))) ++
  (3 :: (List.range n).map (fun i => i32 (vo i))) ++
  (4 :: (List.range (M * n)).map (fun i => i64 (vc i)))

theorem decLines_zero (O : List UInt8) (f : Nat → Int) :
    O ++ decimalLines ((List.range 0).map f) = O := by
  simp [decimalLines]

set_option maxHeartbeats 16000000 in
/-- idx 184..220: `nv_write(2)`, the `lab` loop, `nv_write(3)`, the `orbits` loop,
`nv_write(4)`, the `canong` loop; from just after `densenauty` returns (`rsp = sp - 32`). -/
theorem out_mid {P : Proc → Prop} (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (n M pl po pc : Nat)
    (vl vo vc : Nat → Int) (O : List UInt8) (F : Mem 64 → Prop) (os : OS) (s : MachineData)
    (hn : 0 < n) (hM : 0 < M) (hMn : M * n < 2 ^ 31) (hpl : pl + 4 * n < 2 ^ 63)
    (hpo : po + 4 * n < 2 ^ 63) (hpc : pc + 8 * (M * n) < 2 ^ 63)
    (hsp : s.regs.rsp.toBitVec = sp - 32) (hdf : s.df = false) (htt : TT s)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 pl)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
      MidFr sp n M pl po pc vl vo vc F)))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os'.out (O ++ decimalLines (midOut n M vl vo vc)) ⋆
        MidFr sp n M pl po pc vl vo vc F))) → TT s' →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 221⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 184⟩, os, none⟩ := by
  have hn31 : n < 2 ^ 31 := by
    have : n ≤ M * n := Nat.le_mul_of_pos_left n hM
    omega
  have hM31 : M < 2 ^ 31 := by
    have : M ≤ M * n := Nat.le_mul_of_pos_right M hn
    omega
  have e24 : sp - 32 + 24 = sp - 8 := by bv_omega
  -- nv_write(2)
  refine wcall (ret := chunk000.toExecutable.addrOf 187)
    (target := chunk000.toExecutable.addrOf 187 + 268) 2 O (MidFr sp n M pl po pc vl vo vc F)
    (fun d => d.regs.rbx = s.regs.rbx) hal htt (by rw [c0_w187]; rfl) (by decide) (by decide) ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 24) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os.out O ⋆ MidFr sp n M pl po pc vl vo vc F)) := by
      rw [hsp, e24]; exact hm
    refine eventually_weaken _ _ _ _ ?_ (w184_seg s _ hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbx1, -, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbx1 hm1 ⊢
    rw [hsp, e24] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], hbx1, hdi1, hm1⟩
  rintro d1 s1 os1 hq1 ⟨sbx1, -, -, -, -, -⟩ hsp1 hdf1 - hm1 htt1
  have hb1 : s1.regs.rbx.toBitVec = BitVec.ofNat 64 pl := by rw [sbx1, hq1, hbx]
  unfold MidFr at hm1
  -- the `lab` loop
  have h2 : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 24) ((4 * n : Nat) : Int) ⋆
      (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os1.out (O ++ decimal 2 ++ [10]) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (cell 8 (sp + 8) (po : Int) ⋆
      (cell 4 (sp + 40) (M : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F)))))))))) := by
    rw [hsp1]; ecancel
  have hseg2 := chunk000_eventually' (w187_seg s1 pl n _ (by omega) hb1 h2)
  rw [← denseImage_exe] at hseg2
  refine lift_tt hseg2 htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hd2, hbx2, hbp2⟩ htt2
  simp only at hpc2 hsp2 hdf2 hd2 hbx2 hbp2 htt2 ⊢
  subst hpc2
  clear h2
  refine out_lab pl n vl sp (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (cell 8 (sp + 8) (po : Int) ⋆
      (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
      (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F)))))))
    (O ++ decimal 2 ++ [10]) hal (by omega) ?_ n 0 os1 s2 (by omega) hn
    (by rw [hsp2, hsp1]) (by rw [hdf2, hdf1]) (by rw [hbx2, hb1, Nat.mul_zero, Nat.add_zero])
    (by rw [hbp2]) (by rw [hd2, decLines_zero]; ecancel) htt2
  intro os3 s3 hsp3 hdf3 hm3 htt3
  -- nv_write(3)
  refine wcall (ret := chunk000.toExecutable.addrOf 198)
    (target := chunk000.toExecutable.addrOf 198 + 229) 3
    (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)))
    (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (cell 8 (sp + 8) (po : Int) ⋆
      (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
      (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F))))))))
    (fun _ => True) hal htt3 (by rw [c0_w198]; rfl) (by decide) (by decide) ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s3.dmem =⋆ Owned 8 (s3.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os3.out (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (cell 8 (sp + 8) (po : Int) ⋆
        (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
        (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F)))))))))) := by
      rw [hsp3]; exact hm3
    refine eventually_weaken _ _ _ _ ?_ (w196_seg s3 _ hm')
    rintro ⟨s4, pc4⟩ ⟨hpc4, hsp4, hdf4, hdi4, -, -, hm4⟩
    simp only at hpc4 hsp4 hdf4 hdi4 hm4 ⊢
    rw [hsp3] at hsp4 hm4
    exact ⟨hpc4, hsp4, by rw [hdf4, hdf3], trivial, hdi4, hm4⟩
  rintro - s4 os4 - - hsp4 hdf4 - hm4 htt4
  -- the `orbits` loop
  have h5 : s4.dmem =⋆ cell 8 (s4.regs.rsp.toBitVec + 8) (po : Int) ⋆
      (cell 8 (s4.regs.rsp.toBitVec + 24) ((4 * n : Nat) : Int) ⋆
      (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os4.out
        (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
          decimal 3 ++ [10]) ⋆
      (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆ (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆
      (cell 4 (sp + 40) (M : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F)))))))))) := by
    rw [hsp4]; ecancel
  have hseg5 := chunk000_eventually' (w198_seg s4 po n _ (by omega) h5)
  rw [← denseImage_exe] at hseg5
  refine lift_tt hseg5 htt4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hsp5, hdf5, hd5, hbx5, hbp5⟩ htt5
  simp only at hpc5 hsp5 hdf5 hd5 hbx5 hbp5 htt5 ⊢
  subst hpc5
  clear h5
  refine out_orb po n vo sp (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (cell 8 (sp + 8) (po : Int) ⋆
      (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
      (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F)))))))
    (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
      decimal 3 ++ [10]) hal (by omega) ?_ n 0 os4 s5 (by omega) hn
    (by rw [hsp5, hsp4]) (by rw [hdf5, hdf4]) (by rw [hbx5, Nat.mul_zero, Nat.add_zero])
    (by rw [hbp5]) (by rw [hd5, decLines_zero]; ecancel) htt5
  intro os6 s6 hsp6 hdf6 hm6 htt6
  -- nv_write(4)
  refine wcall (ret := chunk000.toExecutable.addrOf 210)
    (target := chunk000.toExecutable.addrOf 210 + 181) 4
    (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
      decimal 3 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vo j)))
    (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆ (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (cell 8 (sp + 8) (po : Int) ⋆
      (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
      (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F))))))))
    (fun _ => True) hal htt6 (by rw [c0_w210]; rfl) (by decide) (by decide) ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s6.dmem =⋆ Owned 8 (s6.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os6.out (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
          decimal 3 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vo j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆ (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (cell 8 (sp + 8) (po : Int) ⋆
        (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
        (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F)))))))))) := by
      rw [hsp6]; exact hm6
    refine eventually_weaken _ _ _ _ ?_ (w208_seg s6 _ hm')
    rintro ⟨s7, pc7⟩ ⟨hpc7, hsp7, hdf7, hdi7, -, -, hm7⟩
    simp only at hpc7 hsp7 hdf7 hdi7 hm7 ⊢
    rw [hsp6] at hsp7 hm7
    exact ⟨hpc7, hsp7, by rw [hdf7, hdf6], trivial, hdi7, hm7⟩
  rintro - s7 os7 - - hsp7 hdf7 - hm7 htt7
  -- the `canong` loop
  have h8 : s7.dmem =⋆ cell 4 (s7.regs.rsp.toBitVec + 40) (M : Int) ⋆
      (cell 4 s7.regs.rsp.toBitVec (n : Int) ⋆ (cell 8 (s7.regs.rsp.toBitVec + 16) (pc : Int) ⋆
      (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os7.out
        (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
          decimal 3 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vo j)) ++
          decimal 4 ++ [10]) ⋆
      (CellsAt 8 (BitVec.ofNat 64 pc) vc (M * n) ⋆ (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆
      (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆ (cell 8 (sp + 8) (po : Int) ⋆
      (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ F)))))))))) := by
    rw [hsp7]; ecancel
  have hseg8 := chunk000_eventually' (w210_seg s7 M n pc _ hMn hM31 hn31 (by omega) h8)
  rw [← denseImage_exe] at hseg8
  refine lift_tt hseg8 htt7 ?_
  rintro ⟨s8, pc8⟩ ⟨hpc8, hsp8, hdf8, hd8, hbx8, hbp8⟩ htt8
  simp only at hpc8 hsp8 hdf8 hd8 hbx8 hbp8 htt8 ⊢
  subst hpc8
  clear h8
  refine out_cg pc (M * n) vc sp (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆
      (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆ (cell 8 (sp + 8) (po : Int) ⋆
      (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
      (cell 4 sp (n : Int) ⋆ (cell 8 (sp + 16) (pc : Int) ⋆ F)))))))
    (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
      decimal 3 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vo j)) ++
      decimal 4 ++ [10]) hal (by omega) ?_ (M * n) 0 os7 s8 (by omega) (Nat.mul_pos hM hn)
    (by rw [hsp8, hsp7]) (by rw [hdf8, hdf7]) (by rw [hbx8, Nat.mul_zero, Nat.add_zero])
    (by rw [hbp8]) (by rw [hd8, decLines_zero]; ecancel) htt8
  intro os9 s9 hsp9 hdf9 hm9 htt9
  refine hk os9 s9 hsp9 hdf9 ?_ htt9
  have e : O ++ decimalLines (midOut n M vl vo vc) =
      O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
      decimal 3 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vo j)) ++
      decimal 4 ++ [10] ++ decimalLines ((List.range (M * n)).map fun j => i64 (vc j)) := by
    simp [decimalLines, midOut]
  rw [← e] at hm9
  unfold MidFr
  generalize OutState os9.out (O ++ decimalLines (midOut n M vl vo vc)) = OS9 at hm9 ⊢
  exact sep_eqv (by ac_rfl) hm9

end OutU
end Track4.Fn.Harness.Main
