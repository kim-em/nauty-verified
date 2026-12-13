import Track4.Fn.Harness.MainS

/-!
# `main` (chunk 0): the three output loops, in the process

* `out_lab` (`L4012c0`, `addrOf 190` to `196`): `nv_write` of each `lab[i]` (`i32`).
* `out_orb` (`L4012f0`, `addrOf 202` to `208`): each `orbits[i]`.
* `out_cg` (`L401320`, `addrOf 215` to `221`): each of the `m n` words of `canong` (`i64`).

Each by induction on the positions left, the output growing by `decLines_succ`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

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

section OutL
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- The `lab` output loop (`L4012c0`), from position `i < n`. -/
theorem out_lab (a n : Nat) (vs : Nat → Int) (sp : BitVec 64) (F : Mem 64 → Prop)
    (O0 : List UInt8) (hal : sp.toNat % 16 = 0) (ha : a + 4 * n < 2 ^ 63) {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os'.out
        (O0 ++ decimalLines ((List.range n).map fun j => i32 (vs j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s' → Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 196⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData), n - i = j → i < n →
      s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * i) →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n) →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out
        (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s → Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 190⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro i _ _ hj hi; omega
  | succ j ih =>
  intro i os s hj hi hsp hdf hbx hbp hm htt
  have hb := i32_bounds (vs i)
  refine wcall (ret := chunk000.toExecutable.addrOf 194)
    (target := chunk000.toExecutable.addrOf 194 + 244) (i32 (vs i))
    (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j)))
    (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)
    (fun d => d.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) ∧ d.regs.rbp = s.regs.rbp)
    hal htt (by rw [c0_w194]; rfl) hb.1 hb.2 ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Owned 40 (sp - 48) ⋆ (OutState os.out
          (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j))) ⋆ F))) := by
      rw [hsp]; ecancel
    refine eventually_weaken _ _ _ _ ?_ (w190_seg s a n i vs _ hi ha hbx hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbx1, hbp1, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbx1 hbp1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], ⟨hbx1, hbp1⟩, hdi1, by clear hm'; ecancel⟩
  rintro d1 s1 os1 ⟨q1, q2⟩ ⟨sbx, sbp, -, -, -, -⟩ hsp1 hdf1 hst1 hm1 htt1
  have hb1 : s1.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) := by rw [sbx, q1]
  have hp1 : s1.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n) := by rw [sbp, q2, hbp]
  have hseg := chunk000_eventually' (w194_seg s1 a n i hi ha hb1 hp1)
  rw [← denseImage_exe] at hseg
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
/-- The `orbits` output loop (`L4012f0`), from position `i < n`. -/
theorem out_orb (a n : Nat) (vs : Nat → Int) (sp : BitVec 64) (F : Mem 64 → Prop)
    (O0 : List UInt8) (hal : sp.toNat % 16 = 0) (ha : a + 4 * n < 2 ^ 63) {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os'.out
        (O0 ++ decimalLines ((List.range n).map fun j => i32 (vs j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s' → Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 208⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData), n - i = j → i < n →
      s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * i) →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n) →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out
        (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j))) ⋆
        (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s → Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 202⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro i _ _ hj hi; omega
  | succ j ih =>
  intro i os s hj hi hsp hdf hbx hbp hm htt
  have hb := i32_bounds (vs i)
  refine wcall (ret := chunk000.toExecutable.addrOf 206)
    (target := chunk000.toExecutable.addrOf 206 + 196) (i32 (vs i))
    (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j)))
    (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ F)
    (fun d => d.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) ∧ d.regs.rbp = s.regs.rbp)
    hal htt (by rw [c0_w206]; rfl) hb.1 hb.2 ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Owned 40 (sp - 48) ⋆ (OutState os.out
          (O0 ++ decimalLines ((List.range i).map fun j => i32 (vs j))) ⋆ F))) := by
      rw [hsp]; ecancel
    refine eventually_weaken _ _ _ _ ?_ (w202_seg s a n i vs _ hi ha hbx hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbx1, hbp1, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbx1 hbp1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], ⟨hbx1, hbp1⟩, hdi1, by clear hm'; ecancel⟩
  rintro d1 s1 os1 ⟨q1, q2⟩ ⟨sbx, sbp, -, -, -, -⟩ hsp1 hdf1 hst1 hm1 htt1
  have hb1 : s1.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) := by rw [sbx, q1]
  have hp1 : s1.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n) := by rw [sbp, q2, hbp]
  have hseg := chunk000_eventually' (w206_seg s1 a n i hi ha hb1 hp1)
  rw [← denseImage_exe] at hseg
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
/-- The `canong` output loop (`L401320`), from position `i < n`. -/
theorem out_cg (a n : Nat) (vs : Nat → Int) (sp : BitVec 64) (F : Mem 64 → Prop)
    (O0 : List UInt8) (hal : sp.toNat % 16 = 0) (ha : a + 8 * n < 2 ^ 63) {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os'.out
        (O0 ++ decimalLines ((List.range n).map fun j => i64 (vs j))) ⋆
        (CellsAt 8 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s' → Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 221⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData), n - i = j → i < n →
      s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 8 * i) →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 8 * n) →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out
        (O0 ++ decimalLines ((List.range i).map fun j => i64 (vs j))) ⋆
        (CellsAt 8 (BitVec.ofNat 64 a) vs n ⋆ F)))) →
      TT s → Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 215⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro i _ _ hj hi; omega
  | succ j ih =>
  intro i os s hj hi hsp hdf hbx hbp hm htt
  have hb := i64_bounds (vs i)
  refine wcall (ret := chunk000.toExecutable.addrOf 219)
    (target := chunk000.toExecutable.addrOf 219 + 148) (i64 (vs i))
    (O0 ++ decimalLines ((List.range i).map fun j => i64 (vs j)))
    (CellsAt 8 (BitVec.ofNat 64 a) vs n ⋆ F)
    (fun d => d.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 8 * (i + 1)) ∧ d.regs.rbp = s.regs.rbp)
    hal htt (by rw [c0_w219]; rfl) hb.1 hb.2 ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ CellsAt 8 (BitVec.ofNat 64 a) vs n ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Owned 40 (sp - 48) ⋆ (OutState os.out
          (O0 ++ decimalLines ((List.range i).map fun j => i64 (vs j))) ⋆ F))) := by
      rw [hsp]; ecancel
    refine eventually_weaken _ _ _ _ ?_ (w215_seg s a n i vs _ hi ha hbx hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbx1, hbp1, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbx1 hbp1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], ⟨hbx1, hbp1⟩, hdi1, by clear hm'; ecancel⟩
  rintro d1 s1 os1 ⟨q1, q2⟩ ⟨sbx, sbp, -, -, -, -⟩ hsp1 hdf1 hst1 hm1 htt1
  have hb1 : s1.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 8 * (i + 1)) := by rw [sbx, q1]
  have hp1 : s1.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 8 * n) := by rw [sbp, q2, hbp]
  have hseg := chunk000_eventually' (w219_seg s1 a n i hi ha hb1 hp1)
  rw [← denseImage_exe] at hseg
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

end OutL
end Track4.Fn.Harness.Main
