import Track4.Sp.Fn.Harness.MainT

/-!
# The sparse `main` (chunk 0): the output after `sparsenauty`, in the process

* `out_labS` (`L4012a0`, `addrOf 167` to `172`), `out_orbS` (`L4012d0`, `addrOf 179` to `184`):
  `nv_write` of each `lab[i]`, `orbits[i]` (`i32`), by induction on the positions left.
* `out_lo` (`addrOf 159` to `184`): `nv_write(2)` (`rsp = sp - 16`), the pops of the stack
  arguments, the `lab` loop, `nv_write(3)`, the `orbits` loop.
* `stcall`: one statistics load and `nv_write`, the `statsblk` kept as `(statsR sb).At b`.
* `out_tail` (`addrOf 214` to the return): `nv_write(5)`, the eight statistics (`statOutS`),
  the epilogue.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainDefs (i32 i64)

theorem i32_bounds (v : Int) : -2 ^ 63 ≤ i32 v ∧ i32 v < 2 ^ 63 := by
  have h1 := BitVec.le_toInt (BitVec.ofInt 32 v)
  have h2 := @BitVec.toInt_lt 32 (BitVec.ofInt 32 v)
  simp only [i32]
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h1 h2
  constructor <;> omega

theorem i64_bounds (v : Int) : -2 ^ 63 ≤ i64 v ∧ i64 v < 2 ^ 63 := by
  have h1 := BitVec.le_toInt (BitVec.ofInt 64 v)
  have h2 := @BitVec.toInt_lt 64 (BitVec.ofInt 64 v)
  simp only [i64]
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h1 h2
  constructor <;> omega

theorem decLines_succ (f : Nat → Int) (O : List UInt8) (i : Nat) :
    O ++ decimalLines ((List.range i).map f) ++ decimal (f i) ++ [10] =
      O ++ decimalLines ((List.range (i + 1)).map f) := by
  simp [decimalLines, List.range_succ, List.flatMap_append]

theorem decLines_zero (O : List UInt8) (f : Nat → Int) :
    O ++ decimalLines ((List.range 0).map f) = O := by
  simp [decimalLines]

/-- The 40 bytes below `sp - 24` and the two argument slots, as the 40 bytes `nv_write` needs
below `sp - 8` and 16 spare bytes. -/
theorem own_lo (sp : BitVec 64) :
    Owned 40 (sp - 64) ⋆ (Owned 8 (sp - 24) ⋆ Owned 8 (sp - 16)) =
      Owned 16 (sp - 64) ⋆ Owned 40 (sp - 48) := by
  have h1 : Owned 40 (sp - 64) = Owned 16 (sp - 64) ⋆ Owned 24 (sp - 48) := by
    rw [show (40 : Nat) = 16 + 24 from rfl, Owned.split 16 24 _ (by omega),
      show sp - 64 + BitVec.ofNat 64 16 = sp - 48 by bv_omega]
  have h2 : Owned 40 (sp - 48) = Owned 24 (sp - 48) ⋆ (Owned 8 (sp - 24) ⋆ Owned 8 (sp - 16)) := by
    rw [show (40 : Nat) = 24 + (8 + 8) from rfl, Owned.split 24 (8 + 8) _ (by omega),
      Owned.split 8 8 _ (by omega), show sp - 48 + BitVec.ofNat 64 24 = sp - 24 by bv_omega,
      show sp - 24 + BitVec.ofNat 64 8 = sp - 16 by bv_omega]
  rw [h1, h2]
  ac_rfl

section OutL
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- The `lab` output loop (`L4012a0`), from position `i < n`. -/
theorem out_labS (a n : Nat) (vs : Nat → Int) (sp : BitVec 64) (F : Mem 64 → Prop)
    (O0 : List UInt8) (hal : sp.toNat % 16 = 0) (ha : a + 4 * n < 2 ^ 63) {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os'.out
        (O0 ++ decimalLines ((List.range n).map fun j => i32 (vs j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s' → Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 172⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData), n - i = j → i < n →
      s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * i) →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n) →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out
        (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s → Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 167⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro i _ _ hj hi; omega
  | succ j ih =>
  intro i os s hj hi hsp hdf hbx hbp hm htt
  have hb := i32_bounds (vs i)
  refine wcall (ret := chunk000.toExecutable.addrOf 170)
    (target := chunk000.toExecutable.addrOf 170 + 51540) (i32 (vs i))
    (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j)))
    (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)
    (fun d => d.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) ∧ d.regs.rbp = s.regs.rbp)
    hal htt c0_w170 hb.1 hb.2 ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Owned 40 (sp - 48) ⋆ (OutState os.out
          (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j))) ⋆ F))) := by
      rw [hsp]; ecancel
    refine eventually_weaken _ _ _ _ ?_ (s167_seg s a n i vs _ hi ha hbx hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbx1, hbp1, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbx1 hbp1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], ⟨hbx1, hbp1⟩, hdi1, by clear hm'; ecancel⟩
  rintro d1 s1 os1 ⟨q1, q2⟩ ⟨sbx, sbp, -, -, -, -⟩ hsp1 hdf1 hst1 hm1 htt1
  have hb1 : s1.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) := by rw [sbx, q1]
  have hp1 : s1.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n) := by rw [sbp, q2, hbp]
  have hseg := chunk000_eventually' (s170_seg s1 a n i hi ha hb1 hp1)
  rw [← sparseImage_exe] at hseg
  refine lift_tt hseg htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hd2⟩ htt2
  simp only at hpc2 hr2 hdf2 hd2 htt2
  rw [decLines_succ, ← hd2] at hm1
  by_cases hin : i + 1 = n
  · rw [if_pos hin] at hpc2
    subst hpc2
    rw [hin] at hm1
    exact hk os1 s2 (by rw [hr2, hsp1]) (by rw [hdf2, hdf1]) hm1 htt2
  · rw [if_neg hin] at hpc2
    subst hpc2
    exact ih (i + 1) os1 s2 (by omega) (by omega) (by rw [hr2, hsp1]) (by rw [hdf2, hdf1])
      (by rw [hr2, hb1]) (by rw [hr2, hp1]) hm1 htt2

set_option maxHeartbeats 8000000 in
/-- The `orbits` output loop (`L4012d0`), from position `i < n`. -/
theorem out_orbS (a n : Nat) (vs : Nat → Int) (sp : BitVec 64) (F : Mem 64 → Prop)
    (O0 : List UInt8) (hal : sp.toNat % 16 = 0) (ha : a + 4 * n < 2 ^ 63) {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os'.out
        (O0 ++ decimalLines ((List.range n).map fun j => i32 (vs j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s' → Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 184⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData), n - i = j → i < n →
      s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * i) →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n) →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out
        (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s → Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 179⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro i _ _ hj hi; omega
  | succ j ih =>
  intro i os s hj hi hsp hdf hbx hbp hm htt
  have hb := i32_bounds (vs i)
  refine wcall (ret := chunk000.toExecutable.addrOf 182)
    (target := chunk000.toExecutable.addrOf 182 + 51492) (i32 (vs i))
    (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j)))
    (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)
    (fun d => d.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) ∧ d.regs.rbp = s.regs.rbp)
    hal htt c0_w182 hb.1 hb.2 ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Owned 40 (sp - 48) ⋆ (OutState os.out
          (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j))) ⋆ F))) := by
      rw [hsp]; ecancel
    refine eventually_weaken _ _ _ _ ?_ (s179_seg s a n i vs _ hi ha hbx hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbx1, hbp1, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbx1 hbp1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], ⟨hbx1, hbp1⟩, hdi1, by clear hm'; ecancel⟩
  rintro d1 s1 os1 ⟨q1, q2⟩ ⟨sbx, sbp, -, -, -, -⟩ hsp1 hdf1 hst1 hm1 htt1
  have hb1 : s1.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) := by rw [sbx, q1]
  have hp1 : s1.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n) := by rw [sbp, q2, hbp]
  have hseg := chunk000_eventually' (s182_seg s1 a n i hi ha hb1 hp1)
  rw [← sparseImage_exe] at hseg
  refine lift_tt hseg htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hd2⟩ htt2
  simp only at hpc2 hr2 hdf2 hd2 htt2
  rw [decLines_succ, ← hd2] at hm1
  by_cases hin : i + 1 = n
  · rw [if_pos hin] at hpc2
    subst hpc2
    rw [hin] at hm1
    exact hk os1 s2 (by rw [hr2, hsp1]) (by rw [hdf2, hdf1]) hm1 htt2
  · rw [if_neg hin] at hpc2
    subst hpc2
    exact ih (i + 1) os1 s2 (by omega) (by omega) (by rw [hr2, hsp1]) (by rw [hdf2, hdf1])
      (by rw [hr2, hb1]) (by rw [hr2, hp1]) hm1 htt2

/-- `main`'s frame slots and arrays the `lab` and `orbits` loops read (`addrOf 159` to `184`). -/
def LoFr (sp : BitVec 64) (n pl po : Nat) (vl vo : Nat → Int) (F : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
  (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 32) (po : Int) ⋆ F)))

/-- The numbers written from `addrOf 159` to `184`: 2 and `lab`, 3 and `orbits`. -/
def loOut (n : Nat) (vl vo : Nat → Int) : List Int :=
  (2 :: (List.range n).map (fun i => i32 (vl i))) ++
  (3 :: (List.range n).map (fun i => i32 (vo i)))

set_option maxHeartbeats 16000000 in
/-- idx 159..183: `nv_write(2)` (`rsp = sp - 16`), the pops of `sparsenauty`'s stack argument
and padding, the `lab` loop, `nv_write(3)`, the `orbits` loop; from just after `sparsenauty`
returns to the rows loop (`rsp = sp`). -/
theorem out_lo {P : Proc → Prop} (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (n pl po : Nat)
    (vl vo : Nat → Int) (O : List UInt8) (F : Mem 64 → Prop) (os : OS) (s : MachineData)
    (hn : 0 < n) (hpl : pl + 4 * n < 2 ^ 63) (hpo : po + 4 * n < 2 ^ 63)
    (hsp : s.regs.rsp.toBitVec = sp - 16) (hdf : s.df = false) (htt : TT s)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 pl)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 24) ⋆
      (Owned 40 (sp - 64) ⋆ (OutState os.out O ⋆ LoFr sp n pl po vl vo F)))))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os'.out (O ++ decimalLines (loOut n vl vo)) ⋆
        (Owned 16 (sp - 64) ⋆ LoFr sp n pl po vl vo F)))) → TT s' →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 184⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 159⟩, os, none⟩ := by
  have e8 : sp - 16 - 8 = sp - 24 := by bv_omega
  have e48 : sp - 16 - 48 = sp - 64 := by bv_omega
  have hal16 : (sp - 16).toNat % 16 = 0 := by bv_omega
  -- nv_write(2)
  refine wcall (S := sp - 16) (ret := chunk000.toExecutable.addrOf 161)
    (target := chunk000.toExecutable.addrOf 161 + 51567) 2 O
    (Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ LoFr sp n pl po vl vo F))
    (fun d => d.regs.rbx = s.regs.rbx) hal16 htt c0_w161 (by decide) (by decide) ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 16 - 48) ⋆
        (OutState os.out O ⋆ (Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ LoFr sp n pl po vl vo F)))) := by
      rw [hsp, e8, e48]; ecancel
    refine eventually_weaken _ _ _ _ ?_ (s159_seg s _ hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbx1, -, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbx1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], hbx1, hdi1, hm1⟩
  rintro d1 s1 os1 hq1 ⟨sbx1, -, -, -, -, -⟩ hsp1 hdf1 - hm1 htt1
  have hb1 : s1.regs.rbx.toBitVec = BitVec.ofNat 64 pl := by rw [sbx1, hq1, hbx]
  rw [e8, e48] at hm1
  unfold LoFr at hm1
  -- the pops, `rbp = lab + 4 n`
  obtain ⟨F1, hF1⟩ : ∃ F, s1.dmem =⋆ Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 8) ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ F)) := ⟨_, by ecancel⟩
  obtain ⟨b1, hb1l, hF1'⟩ := Owned.elim hF1
  obtain ⟨b2, hb2l, hF2⟩ := Owned.elim (sep_swap hF1')
  have h3 : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 24) ((4 * n : Nat) : Int) ⋆
      (Eq (b1.At s1.regs.rsp.toBitVec) ⋆ (Eq (b2.At (s1.regs.rsp.toBitVec + 8)) ⋆ F1)) := by
    rw [hsp1, show sp - 16 + 24 = sp + 8 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
    exact sep_eqv (by ac_rfl) hF2
  have hseg2 := chunk000_eventually' (s161_seg s1 pl n b1 b2 _ (by omega) hb1l hb2l hb1 h3)
  rw [← sparseImage_exe] at hseg2
  refine lift_tt hseg2 htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hd2, hbx2, hbp2⟩ htt2
  simp only at hpc2 hsp2 hdf2 hd2 hbx2 hbp2 htt2 ⊢
  subst hpc2
  clear h3 hF2 hF1' hF1
  have h4 : s1.dmem =⋆ (Owned 40 (sp - 64) ⋆ (Owned 8 (sp - 24) ⋆ Owned 8 (sp - 16))) ⋆
      (Owned 8 (sp - 8) ⋆ (OutState os1.out (O ++ decimal 2 ++ [10]) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 32) (po : Int) ⋆ F)))))) :=
    sep_eqv (by ac_rfl) hm1
  rw [own_lo] at h4
  clear hm1
  -- the `lab` loop
  refine out_labS pl n vl sp (Owned 16 (sp - 64) ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 32) (po : Int) ⋆ F))))
    (O ++ decimal 2 ++ [10]) hal (by omega) ?_ n 0 os1 s2 (by omega) hn
    (by rw [hsp2, hsp1]; bv_omega) (by rw [hdf2, hdf1]) (by rw [hbx2, hb1, Nat.mul_zero, Nat.add_zero])
    (by rw [hbp2]) (by rw [hd2, decLines_zero]; exact sep_eqv (by ac_rfl) h4) htt2
  intro os3 s3 hsp3 hdf3 hm3 htt3
  -- nv_write(3)
  refine wcall (ret := chunk000.toExecutable.addrOf 174)
    (target := chunk000.toExecutable.addrOf 174 + 51525) 3
    (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)))
    (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (Owned 16 (sp - 64) ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 32) (po : Int) ⋆ F)))))
    (fun _ => True) hal htt3 c0_w174 (by decide) (by decide) ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s3.dmem =⋆ Owned 8 (s3.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os3.out (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (Owned 16 (sp - 64) ⋆ (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆
        (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 32) (po : Int) ⋆ F))))))) := by
      rw [hsp3]; exact hm3
    refine eventually_weaken _ _ _ _ ?_ (s172_seg s3 _ hm')
    rintro ⟨s4, pc4⟩ ⟨hpc4, hsp4, hdf4, hdi4, -, -, hm4⟩
    simp only at hpc4 hsp4 hdf4 hdi4 hm4 ⊢
    rw [hsp3] at hsp4 hm4
    exact ⟨hpc4, hsp4, by rw [hdf4, hdf3], trivial, hdi4, hm4⟩
  rintro - s4 os4 - - hsp4 hdf4 - hm4 htt4
  -- the `orbits` loop
  have h5 : s4.dmem =⋆ cell 8 (s4.regs.rsp.toBitVec + 32) (po : Int) ⋆
      (cell 8 (s4.regs.rsp.toBitVec + 8) ((4 * n : Nat) : Int) ⋆
      (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os4.out
        (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
          decimal 3 ++ [10]) ⋆
      (CellsAt 4 (BitVec.ofNat 64 po) vo n ⋆ (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆
      (Owned 16 (sp - 64) ⋆ F))))))) := by
    rw [hsp4]; ecancel
  have hseg5 := chunk000_eventually' (s174_seg s4 po n _ (by omega) h5)
  rw [← sparseImage_exe] at hseg5
  refine lift_tt hseg5 htt4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hsp5, hdf5, hd5, hbx5, hbp5⟩ htt5
  simp only at hpc5 hsp5 hdf5 hd5 hbx5 hbp5 htt5 ⊢
  subst hpc5
  clear h5
  refine out_orbS po n vo sp (CellsAt 4 (BitVec.ofNat 64 pl) vl n ⋆ (Owned 16 (sp - 64) ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 32) (po : Int) ⋆ F))))
    (O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
      decimal 3 ++ [10]) hal (by omega) ?_ n 0 os4 s5 (by omega) hn
    (by rw [hsp5, hsp4]) (by rw [hdf5, hdf4]) (by rw [hbx5, Nat.mul_zero, Nat.add_zero])
    (by rw [hbp5]) (by rw [hd5, decLines_zero]; ecancel) htt5
  intro os6 s6 hsp6 hdf6 hm6 htt6
  refine hk os6 s6 hsp6 hdf6 ?_ htt6
  have e : O ++ decimalLines (loOut n vl vo) =
      O ++ decimal 2 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vl j)) ++
      decimal 3 ++ [10] ++ decimalLines ((List.range n).map fun j => i32 (vo j)) := by
    simp [decimalLines, loOut]
  rw [← e] at hm6
  unfold LoFr
  generalize OutState os6.out (O ++ decimalLines (loOut n vl vo)) = OS6 at hm6 ⊢
  exact sep_eqv (by ac_rfl) hm6

theorem stat_eq (sp : BitVec 64) (b : StatsF → Int) (f : StatsF) (w : Nat) (off : BitVec 64)
    (hw : StatsF.width f = w) (hoff : sp + 224 + BitVec.ofNat 64 f.off = sp + off) :
    (statsR (sp + 224)).At b =
      Eq ((Int.toBytes w (b f)).At (sp + off)) ⋆ (statsR (sp + 224)).rest b f := by
  rw [(statsR (sp + 224)).focus b f]
  unfold cell
  have h1 : (statsR (sp + 224)).width f = w := hw
  have h2 : (statsR (sp + 224)).addr f = sp + off := hoff
  rw [h1, h2]

set_option maxHeartbeats 4000000 in
/-- One statistics call: a step1 segment loading member `f` into `rdi`, then `nv_write`. -/
theorem stcall {P : Proc → Prop} (K K2 : Nat) (D : Int64) (w : Nat) (off : BitVec 64)
    (cv : Int → Int) (hcv : ∀ v, -2 ^ 63 ≤ cv v ∧ cv v < 2 ^ 63)
    (hD : chunk000.toExecutable.addrOf K2 + D = Int64.ofInt 0x40dc00)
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
    (f : StatsF) (hw : StatsF.width f = w) (hoff : ∀ sp : BitVec 64, sp + 224 + BitVec.ofNat 64 f.off = sp + off)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (b : StatsF → Int) (O : List UInt8)
    (F : Mem 64 → Prop) (os : OS) (s : MachineData) (hsp : s.regs.rsp.toBitVec = sp)
    (hdf : s.df = false) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
      ((statsR (sp + 224)).At b ⋆ F))))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os'.out (O ++ decimal (cv (b f)) ++ [10]) ⋆ ((statsR (sp + 224)).At b ⋆ F)))) →
      TT s' →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf K2⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf K⟩, os, none⟩ := by
  rw [stat_eq sp b f w off hw (hoff sp)] at hm
  refine wcall (ret := chunk000.toExecutable.addrOf K2)
    (target := chunk000.toExecutable.addrOf K2 + D) (cv (b f)) O
    (Eq ((Int.toBytes w (b f)).At (sp + off)) ⋆ ((statsR (sp + 224)).rest b f ⋆ F))
    (fun _ => True) hal htt hD (hcv _).1 (hcv _).2 ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ Eq ((Int.toBytes w (b f)).At (s.regs.rsp.toBitVec + off)) ⋆
        (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
          ((statsR (sp + 224)).rest b f ⋆ F)))) := by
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
/-- idx 214..241: `nv_write(5)`, the eight statistics, the epilogue. -/
theorem out_tail {P : Proc → Prop} (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (t0 : MachineData)
    (ra : Int64) (b : StatsF → Int) (O : List UInt8) (F : Mem 64 → Prop) (os : OS) (s : MachineData)
    (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
      ((statsR (sp + 224)).At b ⋆ (Saved (sp + 376) t0 ⋆ (RetCell ra (sp + 376) ⋆ F))))))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp + 384 → s'.df = false →
      SavedRegs t0 s' → s'.regs.rax.toBitVec = 0#64 →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os'.out (O ++ decimalLines (5 :: statOutS b)) ⋆
        ((statsR (sp + 224)).At b ⋆ (Saved (sp + 376) t0 ⋆ (RetCell ra (sp + 376) ⋆ F)))))) →
      Eventually (Proc.step sparseImage) P ⟨⟨s', ra⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 214⟩, os, none⟩ := by
  refine wcall (ret := chunk000.toExecutable.addrOf 216)
    (target := chunk000.toExecutable.addrOf 216 + 51354) 5 O
    ((statsR (sp + 224)).At b ⋆ (Saved (sp + 376) t0 ⋆ (RetCell ra (sp + 376) ⋆ F)))
    (fun _ => True) hal htt c0_w216 (by decide) (by decide) ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os.out O ⋆ ((statsR (sp + 224)).At b ⋆ (Saved (sp + 376) t0 ⋆
          (RetCell ra (sp + 376) ⋆ F))))) := by
      rw [hsp]; exact hm
    refine eventually_weaken _ _ _ _ ?_ (s214_seg s _ hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, -, -, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], trivial, hdi1, hm1⟩
  rintro - s0 os0 - - hsp0 hdf0 - hm0 htt0
  refine stcall 216 218 51341 4 236 i32 i32_bounds c0_w218 st216_seg .numorbits rfl
    (fun sp => by show sp + 224 + BitVec.ofNat 64 12 = sp + 236; bv_omega) sp hal b _ _ os0 s0
    hsp0 hdf0 htt0 hm0 ?_
  intro os1 s1 hsp1 hdf1 hm1 htt1
  refine stcall 218 220 51328 4 240 i32 i32_bounds c0_w220 st218_seg .numgenerators rfl
    (fun sp => by show sp + 224 + BitVec.ofNat 64 16 = sp + 240; bv_omega) sp hal b _ _ os1 s1
    hsp1 hdf1 htt1 hm1 ?_
  intro os2 s2 hsp2 hdf2 hm2 htt2
  refine stcall 220 222 51315 8 248 i64 i64_bounds c0_w222 st220_seg .numnodes rfl
    (fun sp => by show sp + 224 + BitVec.ofNat 64 24 = sp + 248; bv_omega) sp hal b _ _ os2 s2
    hsp2 hdf2 htt2 hm2 ?_
  intro os3 s3 hsp3 hdf3 hm3 htt3
  refine stcall 222 224 51302 8 256 i64 i64_bounds c0_w224 st222_seg .numbadleaves rfl
    (fun sp => by show sp + 224 + BitVec.ofNat 64 32 = sp + 256; bv_omega) sp hal b _ _ os3 s3
    hsp3 hdf3 htt3 hm3 ?_
  intro os4 s4 hsp4 hdf4 hm4 htt4
  refine stcall 224 226 51289 4 264 i32 i32_bounds c0_w226 st224_seg .maxlevel rfl
    (fun sp => by show sp + 224 + BitVec.ofNat 64 40 = sp + 264; bv_omega) sp hal b _ _ os4 s4
    hsp4 hdf4 htt4 hm4 ?_
  intro os5 s5 hsp5 hdf5 hm5 htt5
  refine stcall 226 228 51276 8 272 i64 i64_bounds c0_w228 st226_seg .tctotal rfl
    (fun sp => by show sp + 224 + BitVec.ofNat 64 48 = sp + 272; bv_omega) sp hal b _ _ os5 s5
    hsp5 hdf5 htt5 hm5 ?_
  intro os6 s6 hsp6 hdf6 hm6 htt6
  refine stcall 228 230 51263 8 280 i64 i64_bounds c0_w230 st228_seg .canupdates rfl
    (fun sp => by show sp + 224 + BitVec.ofNat 64 56 = sp + 280; bv_omega) sp hal b _ _ os6 s6
    hsp6 hdf6 htt6 hm6 ?_
  intro os7 s7 hsp7 hdf7 hm7 htt7
  refine stcall 230 232 51250 4 244 i32 i32_bounds c0_w232 st230_seg .errstatus rfl
    (fun sp => by show sp + 224 + BitVec.ofNat 64 20 = sp + 244; bv_omega) sp hal b _ _ os7 s7
    hsp7 hdf7 htt7 hm7 ?_
  intro os8 s8 hsp8 hdf8 hm8 htt8
  have hm9 : s8.dmem =⋆ Saved (s8.regs.rsp.toBitVec + 376) t0 ⋆
      (RetCell ra (s8.regs.rsp.toBitVec + 376) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os8.out (O ++ decimalLines (5 :: statOutS b)) ⋆ ((statsR (sp + 224)).At b ⋆ F))))) := by
    rw [hsp8]
    have e : O ++ decimalLines (5 :: statOutS b) = O ++ decimal 5 ++ [10] ++
        decimal (i32 (b .numorbits)) ++ [10] ++ decimal (i32 (b .numgenerators)) ++ [10] ++
        decimal (i64 (b .numnodes)) ++ [10] ++ decimal (i64 (b .numbadleaves)) ++ [10] ++
        decimal (i32 (b .maxlevel)) ++ [10] ++ decimal (i64 (b .tctotal)) ++ [10] ++
        decimal (i64 (b .canupdates)) ++ [10] ++ decimal (i32 (b .errstatus)) ++ [10] := by
      simp [decimalLines, statOutS]
    rw [← e] at hm8
    generalize (statsR (sp + 224)).At b = SA at hm8 ⊢
    generalize Saved (sp + 376) t0 = SV at hm8 ⊢
    generalize RetCell ra (sp + 376) = RC at hm8 ⊢
    generalize OutState os8.out (O ++ decimalLines (5 :: statOutS b)) = OS8 at hm8 ⊢
    exact sep_eqv (by ac_rfl) hm8
  have hseg := chunk000_eventually' (epi_seg s8 t0 ra _ hm9)
  rw [← sparseImage_exe] at hseg
  refine lift_tt hseg htt8 ?_
  rintro ⟨s9, pc9⟩ ⟨hpc9, hsp9, hdf9, hsav9, hd9, hrax9⟩ -
  simp only at hpc9 hsp9 hdf9 hsav9 hd9 hrax9 ⊢
  rw [hpc9]
  refine hk os8 s9 (by rw [hsp9, hsp8]) (by rw [hdf9, hdf8]) hsav9 hrax9 ?_
  rw [hd9]
  rw [hsp8] at hm9
  generalize (statsR (sp + 224)).At b = SA at hm9 ⊢
  generalize Saved (sp + 376) t0 = SV at hm9 ⊢
  generalize RetCell ra (sp + 376) = RC at hm9 ⊢
  generalize OutState os8.out (O ++ decimalLines (5 :: statOutS b)) = OS8 at hm9 ⊢
  exact sep_eqv (by ac_rfl) hm9


end OutL
end Track4.Sp.Fn.Harness.Main
