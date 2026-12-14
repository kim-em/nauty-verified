import Track4.Sp.Fn.Harness.MainV

/-!
# The sparse `main` (chunk 0): the canonical graph's rows, in the process (idx 184..213)

* `out_inner` (`L401320`, `addrOf 199` to `210`): the entries `e[v[i] + j]` of row `i`.
* `out_outer` (`L4012f8`, `addrOf 189` to `214`): the rows `i`, each `d[i]` then its entries.
* `out_rows` (`addrOf 184` to `214`): `nv_write(4)` and all `n` rows (`rowOutS`).

Each loop by induction on the positions left, the output growing by one decimal line per
`nv_write`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainDefs (i32 i64)
open Track4.SparseDispatch (SgLoc)

theorem rdecLines_succ (f : Nat → Int) (O : List UInt8) (i : Nat) :
    O ++ decimalLines ((List.range i).map f) ++ decimal (f i) ++ [10] =
      O ++ decimalLines ((List.range (i + 1)).map f) := by
  simp [decimalLines, List.range_succ, List.flatMap_append]

theorem rows_zero (O : List UInt8) (vv dv ev : Nat → Int) :
    O ++ decimal 4 ++ [10] = O ++ decimalLines (4 :: (List.range 0).flatMap (rowOutS vv dv ev)) := by
  simp [decimalLines]

theorem rows_succ (O : List UInt8) (vv dv ev : Nat → Int) (i : Nat) :
    O ++ decimalLines (4 :: (List.range i).flatMap (rowOutS vv dv ev)) ++ decimal (i32 (dv i)) ++
      [10] ++ decimalLines ((List.range (dv i).toNat).map (fun j => i32 (ev ((vv i).toNat + j)))) =
    O ++ decimalLines (4 :: (List.range (i + 1)).flatMap (rowOutS vv dv ev)) := by
  simp [decimalLines, List.range_succ, List.flatMap_append, rowOutS]

theorem dec_nil (O : List UInt8) (f : Nat → Int) : O = O ++ decimalLines ((List.range 0).map f) := by
  simp [decimalLines]

theorem ri32_bounds (v : Int) : -2 ^ 63 ≤ i32 v ∧ i32 v < 2 ^ 63 := by
  have h1 := BitVec.le_toInt (BitVec.ofInt 32 v)
  have h2 := @BitVec.toInt_lt 32 (BitVec.ofInt 32 v)
  simp only [i32]
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h1 h2
  constructor <;> omega

/-- The rows loops' frame slots and arrays: the bound `4 n` (`0x8`), `canong.v`, `.d`, `.e`
(`0x98`, `0xa8`, `0xb0`) and the three arrays. -/
def RowsM (n nde pv pd pe : Nat) (sp : BitVec 64) (vv dv ev : Nat → Int) (X : Mem 64 → Prop) :
    Mem 64 → Prop :=
  cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (pv : Int) ⋆
  (cell 8 (sp + 168) (pd : Int) ⋆ (cell 8 (sp + 176) (pe : Int) ⋆
  (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆
  (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ X))))))

theorem rowsM_eq (n nde : Nat) (sp : BitVec 64) (L : SgLoc) (vv dv ev : Nat → Int)
    (X A B C : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (ptr L.v) ⋆
      (cell 8 (sp + 168) (ptr L.d) ⋆ (cell 8 (sp + 176) (ptr L.e) ⋆ (CellsAt 8 L.v vv n ⋆
      (CellsAt 4 L.d dv n ⋆ (CellsAt 4 L.e ev nde ⋆ X)))))))))) =
    (A ⋆ (B ⋆ (C ⋆ RowsM n nde L.v.toNat L.d.toNat L.e.toNat sp vv dv ev X))) := by
  simp only [RowsM, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section OutW
attribute [local instance] chunk000_layout

set_option maxHeartbeats 16000000 in
/-- The entries loop (`L401320`) of row `i` (`d[i] = dg`, `v[i] = w`), from entry `j < dg`. -/
theorem out_inner {P : Proc → Prop} (n nde pv pd pe i w dg : Nat) (vv dv ev : Nat → Int)
    (sp : BitVec 64) (X : Mem 64 → Prop) (Ob : List UInt8) (hal : sp.toNat % 16 = 0)
    (hi : i < n) (hn : n < 2 ^ 30) (hpv : pv + 8 * n ≤ 2 ^ 47) (hpd : pd + 4 * n ≤ 2 ^ 47)
    (hpe : pe + 4 * nde ≤ 2 ^ 47) (hdg : dv i = (dg : Int)) (hdgn : dg ≤ n) (hwd : w + dg ≤ nde)
    (hvi : vv i = (w : Int))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      s'.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i) → s'.regs.rax.toBitVec = BitVec.ofNat 64 pd →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os'.out
        (Ob ++ decimalLines ((List.range dg).map fun j => i32 (ev (w + j)))) ⋆
        RowsM n nde pv pd pe sp vv dv ev X))) →
      TT s' → Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 210⟩, os', none⟩) :
    ∀ (k j : Nat) (os : OS) (s : MachineData), dg - j = k → j < dg →
      s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx.toBitVec = BitVec.ofNat 64 j →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i) →
      s.regs.r12.toBitVec = BitVec.ofNat 64 (8 * i) →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out
        (Ob ++ decimalLines ((List.range j).map fun j => i32 (ev (w + j)))) ⋆
        RowsM n nde pv pd pe sp vv dv ev X))) →
      TT s → Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 199⟩, os, none⟩ := by
  intro k
  induction k with
  | zero => intro j _ _ hkj hj; omega
  | succ k ih =>
  intro j os s hkj hj hsp hdf hbx hbp h12 hm htt
  have hb := ri32_bounds (ev (w + j))
  refine wcall (ret := chunk000.toExecutable.addrOf 207)
    (target := chunk000.toExecutable.addrOf 207 + 51388) (i32 (ev (w + j)))
    (Ob ++ decimalLines ((List.range j).map fun j => i32 (ev (w + j))))
    (RowsM n nde pv pd pe sp vv dv ev X)
    (fun d => d.regs.rbx.toBitVec = BitVec.ofNat 64 (j + 1) ∧ d.regs.rbp = s.regs.rbp ∧
      d.regs.r12 = s.regs.r12)
    hal htt c0_w207 hb.1 hb.2 ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 152) (pv : Int) ⋆
        (cell 8 (s.regs.rsp.toBitVec + 176) (pe : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆
        (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Owned 40 (sp - 48) ⋆ (OutState os.out
          (Ob ++ decimalLines ((List.range j).map fun j => i32 (ev (w + j)))) ⋆
        (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 168) (pd : Int) ⋆
        (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ X))))))))) := by
      rw [hsp]; exact sep_eqv (by simp only [RowsM]; ac_rfl) hm
    refine eventually_weaken _ _ _ _ ?_
      (r199_seg s pv pe n nde i j w vv ev _ hi (by omega) (by omega) hpv hpe hvi h12 hbx hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbx1, hbp1, h121, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbx1 hbp1 h121 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], ⟨hbx1, hbp1, h121⟩, hdi1,
      sep_eqv (by simp only [RowsM]; ac_rfl) hm1⟩
  rintro d1 s1 os1 ⟨q1, q2, q3⟩ ⟨sbx, sbp, s12, -, -, -⟩ hsp1 hdf1 hst1 hm1 htt1
  have hb1 : s1.regs.rbx.toBitVec = BitVec.ofNat 64 (j + 1) := by rw [sbx, q1]
  have hp1 : s1.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i) := by rw [sbp, q2, hbp]
  have h121 : s1.regs.r12.toBitVec = BitVec.ofNat 64 (8 * i) := by rw [s12, q3, h12]
  rw [rdecLines_succ] at hm1
  have hm1' : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 168) (pd : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
      (OutState os1.out (Ob ++ decimalLines ((List.range (j + 1)).map fun j => i32 (ev (w + j)))) ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (pv : Int) ⋆
      (cell 8 (sp + 176) (pe : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ X))))))))) := by
    rw [hsp1]; exact sep_eqv (by simp only [RowsM]; ac_rfl) hm1
  have hseg := chunk000_eventually'
    (r207_seg s1 pd n i dg j dv _ hi (by omega) hdg (by omega) (by omega) hp1 hb1 hm1')
  rw [← sparseImage_exe] at hseg
  refine lift_tt hseg htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hd2, hbx2, hbp2, h122, hax2⟩ htt2
  simp only at hpc2 hr2 hdf2 hd2 hbx2 hbp2 h122 hax2 htt2
  rw [← hd2] at hm1
  by_cases hjd : j + 1 < dg
  · rw [if_pos hjd] at hpc2
    subst hpc2
    exact ih (j + 1) os1 s2 (by omega) hjd (by rw [hr2, hsp1]) (by rw [hdf2, hdf1])
      (by rw [hbx2, hb1]) (by rw [hbp2, hp1]) (by rw [h122, h121]) hm1 htt2
  · rw [if_neg hjd] at hpc2
    subst hpc2
    have hje : j + 1 = dg := by omega
    rw [hje] at hm1
    exact hk os1 s2 (by rw [hr2, hsp1]) (by rw [hdf2, hdf1]) (by rw [hbp2, hp1]) hax2 hm1 htt2

set_option maxHeartbeats 16000000 in
/-- The rows loop (`L4012f8`), from row `i < n`. -/
theorem out_outer {P : Proc → Prop} (n nde pv pd pe : Nat) (vv dv ev : Nat → Int)
    (sp : BitVec 64) (X : Mem 64 → Prop) (O : List UInt8) (hal : sp.toNat % 16 = 0)
    (hn : n < 2 ^ 30) (hd : ∀ i < n, 0 ≤ dv i ∧ dv i ≤ n)
    (hv : ∀ i < n, 0 ≤ vv i ∧ (vv i).toNat + (dv i).toNat ≤ nde)
    (hpv : pv + 8 * n ≤ 2 ^ 47) (hpd : pd + 4 * n ≤ 2 ^ 47) (hpe : pe + 4 * nde ≤ 2 ^ 47)
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os'.out
        (O ++ decimalLines (4 :: (List.range n).flatMap (rowOutS vv dv ev))) ⋆
        RowsM n nde pv pd pe sp vv dv ev X))) →
      TT s' → Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 214⟩, os', none⟩) :
    ∀ (k i : Nat) (os : OS) (s : MachineData), n - i = k → i < n →
      s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rax.toBitVec = BitVec.ofNat 64 pd →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i) →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out
        (O ++ decimalLines (4 :: (List.range i).flatMap (rowOutS vv dv ev))) ⋆
        RowsM n nde pv pd pe sp vv dv ev X))) →
      TT s → Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 189⟩, os, none⟩ := by
  intro k
  induction k with
  | zero => intro i _ _ hki hi; omega
  | succ k ih =>
  intro i os s hki hi hsp hdf hax hbp hm htt
  -- from `L401351` (`addrOf 210`), row `i` written
  have h210 : ∀ (os1 : OS) (s1 : MachineData), s1.regs.rsp.toBitVec = sp → s1.df = false →
      s1.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i) → s1.regs.rax.toBitVec = BitVec.ofNat 64 pd →
      (s1.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os1.out
        (O ++ decimalLines (4 :: (List.range (i + 1)).flatMap (rowOutS vv dv ev))) ⋆
        RowsM n nde pv pd pe sp vv dv ev X))) →
      TT s1 →
      Eventually (Proc.step sparseImage) P ⟨⟨s1, chunk000.toExecutable.addrOf 210⟩, os1, none⟩ := by
    intro os1 s1 hsp1 hdf1 hbp1 hax1 hm1 htt1
    have hm1' : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 8) ((4 * n : Nat) : Int) ⋆
        (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os1.out
        (O ++ decimalLines (4 :: (List.range (i + 1)).flatMap (rowOutS vv dv ev))) ⋆
        (cell 8 (sp + 152) (pv : Int) ⋆ (cell 8 (sp + 168) (pd : Int) ⋆
        (cell 8 (sp + 176) (pe : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆
        (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ X))))))))) := by
      rw [hsp1]; exact sep_eqv (by simp only [RowsM]; ac_rfl) hm1
    have hseg := chunk000_eventually' (r210_seg s1 n i _ hi hn hbp1 hm1')
    rw [← sparseImage_exe] at hseg
    refine lift_tt hseg htt1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hd2, hax2, hbp2⟩ htt2
    simp only at hpc2 hr2 hdf2 hd2 hax2 hbp2 htt2
    rw [← hd2] at hm1
    by_cases hin : i + 1 = n
    · rw [if_pos hin] at hpc2
      subst hpc2
      rw [hin] at hm1
      exact hk os1 s2 (by rw [hr2, hsp1]) (by rw [hdf2, hdf1]) hm1 htt2
    · rw [if_neg hin] at hpc2
      subst hpc2
      exact ih (i + 1) os1 s2 (by omega) (by omega) (by rw [hr2, hsp1]) (by rw [hdf2, hdf1])
        (by rw [hax2, hax1]) hbp2 hm1 htt2
  obtain ⟨hd0, hdn⟩ := hd i hi
  obtain ⟨hv0, hvd⟩ := hv i hi
  have hdg : dv i = ((dv i).toNat : Int) := (Int.toNat_of_nonneg hd0).symm
  have hvi : vv i = ((vv i).toNat : Int) := (Int.toNat_of_nonneg hv0).symm
  have hdgn : (dv i).toNat ≤ n := by omega
  have hb := ri32_bounds (dv i)
  refine wcall (ret := chunk000.toExecutable.addrOf 192)
    (target := chunk000.toExecutable.addrOf 192 + 51455) (i32 (dv i))
    (O ++ decimalLines (4 :: (List.range i).flatMap (rowOutS vv dv ev)))
    (RowsM n nde pv pd pe sp vv dv ev X)
    (fun d => d.regs.rbp = s.regs.rbp)
    hal htt c0_w192 hb.1 hb.2 ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆
        (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out
        (O ++ decimalLines (4 :: (List.range i).flatMap (rowOutS vv dv ev))) ⋆
        (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (pv : Int) ⋆
        (cell 8 (sp + 168) (pd : Int) ⋆ (cell 8 (sp + 176) (pe : Int) ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ X))))))))) := by
      rw [hsp]; exact sep_eqv (by simp only [RowsM]; ac_rfl) hm
    refine eventually_weaken _ _ _ _ ?_ (r189_seg s pd n i dv _ hi hpd hax hbp hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbp1, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbp1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], hbp1, hdi1, sep_eqv (by simp only [RowsM]; ac_rfl) hm1⟩
  rintro d1 s1 os1 q1 ⟨-, sbp, -, -, -, -⟩ hsp1 hdf1 hst1 hm1 htt1
  have hp1 : s1.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i) := by rw [sbp, q1, hbp]
  have hm1' : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 168) (pd : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
      (OutState os1.out (O ++ decimalLines (4 :: (List.range i).flatMap (rowOutS vv dv ev)) ++
        decimal (i32 (dv i)) ++ [10]) ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (pv : Int) ⋆
      (cell 8 (sp + 176) (pe : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ X))))))))) := by
    rw [hsp1]; exact sep_eqv (by simp only [RowsM]; ac_rfl) hm1
  have hseg := chunk000_eventually'
    (r192_seg s1 pd n i (dv i).toNat dv _ hi hpd hdg (by omega) hp1 hm1')
  rw [← sparseImage_exe] at hseg
  refine lift_tt hseg htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hd2, hbp2, hax2⟩ htt2
  simp only at hpc2 hr2 hdf2 hd2 hbp2 hax2 htt2
  rw [← hd2] at hm1
  by_cases h0 : (dv i).toNat = 0
  · rw [if_pos h0] at hpc2
    subst hpc2
    refine h210 os1 s2 (by rw [hr2, hsp1]) (by rw [hdf2, hdf1]) (by rw [hbp2, hp1]) hax2 ?_ htt2
    rw [← rows_succ, h0, ← dec_nil]
    exact hm1
  · rw [if_neg h0] at hpc2
    subst hpc2
    have hseg3 := chunk000_eventually' (r196_seg s2 i (by omega) (by rw [hbp2, hp1]))
    rw [← sparseImage_exe] at hseg3
    refine lift_tt hseg3 htt2 ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hr3, hdf3, hd3, hbp3, h123, hbx3⟩ htt3
    simp only at hpc3 hr3 hdf3 hd3 hbp3 h123 hbx3 htt3
    subst hpc3
    rw [← hd3] at hm1
    rw [dec_nil (O ++ decimalLines (4 :: (List.range i).flatMap (rowOutS vv dv ev)) ++
      decimal (i32 (dv i)) ++ [10]) (fun j => i32 (ev ((vv i).toNat + j)))] at hm1
    exact out_inner n nde pv pd pe i (vv i).toNat (dv i).toNat vv dv ev sp X _ hal hi hn hpv hpd hpe
      hdg hdgn hvd hvi
      (fun os' s' a b c d e f => h210 os' s' a b c d (by rw [rows_succ] at e; exact e) f)
      _ 0 os1 s3 rfl (by omega) (by rw [hr3, hr2, hsp1]) (by rw [hdf3, hdf2, hdf1]) hbx3
      (by rw [hbp3, hbp2, hp1]) h123 hm1 htt3

set_option maxHeartbeats 16000000 in
/-- idx 184..213: `nv_write(4)`, then each row `i` of the canonical graph: `d[i]`, then the
`d[i]` entries `e[v[i] + j]` (`rowOutS`). -/
theorem out_rows {P : Proc → Prop} {n nde : Nat} (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (L : SgLoc)
    (vv dv ev : Nat → Int) (hn0 : 0 < n) (hn : n < 2 ^ 30) (hnde : 4 * nde ≤ 2 ^ 40)
    (hd : ∀ i < n, 0 ≤ dv i ∧ dv i ≤ n) (hv : ∀ i < n, 0 ≤ vv i ∧ (vv i).toNat + (dv i).toNat ≤ nde)
    (hLv : L.v.toNat + 8 * n ≤ 2 ^ 47) (hLd : L.d.toNat + 4 * n ≤ 2 ^ 47) (hLe : L.e.toNat + 4 * nde ≤ 2 ^ 47)
    (O : List UInt8) (X : Mem 64 → Prop) (os : OS) (s : MachineData)
    (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (ptr L.v) ⋆ (cell 8 (sp + 168) (ptr L.d) ⋆
      (cell 8 (sp + 176) (ptr L.e) ⋆ (CellsAt 8 L.v vv n ⋆ (CellsAt 4 L.d dv n ⋆
      (CellsAt 4 L.e ev nde ⋆ X))))))))))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false → TT s' →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os'.out (O ++ decimalLines (4 :: (List.range n).flatMap (rowOutS vv dv ev))) ⋆
        (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (ptr L.v) ⋆ (cell 8 (sp + 168) (ptr L.d) ⋆
        (cell 8 (sp + 176) (ptr L.e) ⋆ (CellsAt 8 L.v vv n ⋆ (CellsAt 4 L.d dv n ⋆
        (CellsAt 4 L.e ev nde ⋆ X)))))))))) →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 214⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 184⟩, os, none⟩ := by
  rw [rowsM_eq] at hm
  refine wcall (ret := chunk000.toExecutable.addrOf 187)
    (target := chunk000.toExecutable.addrOf 187 + 51475) 4 O
    (RowsM n nde L.v.toNat L.d.toNat L.e.toNat sp vv dv ev X)
    (fun d => d.regs.rbp.toBitVec = 0#64) hal htt c0_w187 (by decide) (by decide) ?_ ?_
  · rw [sparseImage_exe]
    refine chunk000_eventually' ?_
    have hm' : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os.out O ⋆ RowsM n nde L.v.toNat L.d.toNat L.e.toNat sp vv dv ev X)) := by
      rw [hsp]; exact hm
    refine eventually_weaken _ _ _ _ ?_ (r184_seg s _ hm')
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hbp1, hm1⟩
    simp only at hpc1 hsp1 hdf1 hdi1 hbp1 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], hbp1, hdi1, hm1⟩
  rintro d1 s1 os1 q1 ⟨-, sbp, -, -, -, -⟩ hsp1 hdf1 hst1 hm1 htt1
  rw [rows_zero O vv dv ev] at hm1
  have hm1' : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 168) (L.d.toNat : Int) ⋆
      (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os1.out
        (O ++ decimalLines (4 :: (List.range 0).flatMap (rowOutS vv dv ev))) ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (L.v.toNat : Int) ⋆
      (cell 8 (sp + 176) (L.e.toNat : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 L.v.toNat) vv n ⋆
      (CellsAt 4 (BitVec.ofNat 64 L.d.toNat) dv n ⋆ (CellsAt 4 (BitVec.ofNat 64 L.e.toNat) ev nde ⋆
        X))))))))) := by
    rw [hsp1]; exact sep_eqv (by simp only [RowsM]; ac_rfl) hm1
  have hseg := chunk000_eventually' (r187_seg s1 L.d.toNat _ (by omega) hm1')
  rw [← sparseImage_exe] at hseg
  refine lift_tt hseg htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hd2, hbp2, hax2⟩ htt2
  simp only at hpc2 hr2 hdf2 hd2 hbp2 hax2 htt2
  subst hpc2
  rw [← hd2] at hm1
  refine out_outer n nde L.v.toNat L.d.toNat L.e.toNat vv dv ev sp X O hal hn hd hv hLv hLd hLe
    (fun os' s' a b c d => hk os' s' a b d (by rw [rowsM_eq]; exact c)) n 0 os1 s2 (by omega) hn0
    (by rw [hr2, hsp1]) (by rw [hdf2, hdf1]) hax2 ?_ hm1 htt2
  rw [hbp2, sbp, q1]; try rfl

end OutW
end Track4.Sp.Fn.Harness.Main
