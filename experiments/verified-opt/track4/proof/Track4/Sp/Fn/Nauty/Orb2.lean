import Track4.Sp.Fn.Nauty.Orb

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-!
# `nauty()`: `orbits[i] = i`, indices 514 to 548

* `orb_tb` (541 → 548): the tail's second and third cells (`jge 4046c7` at 0x404705/0x404711);
* `orb_cmp` (514): `jbe 404dc9` taken iff `n ≤ 3` (then `xor eax` and the tail from 0);
* `orb_exit` (532 → 536/548): `eax = 4 (n / 4)`, `je 4046c7` iff `n % 4 = 0`;
* `orb_tail` (536 → 548), `orb_seg` (514 → 548): afterwards `orbits` holds `i` at `i < n`.
-/

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
theorem orb_tb (s : MachineData) (po : BitVec 64) (n t : Nat) (w : Nat → Int) (F : Mem 64 → Prop)
    (ht : t < n) (ht3 : n ≤ t + 3) (hn : n < 2 ^ 31) (hpo : po.toNat + 4 * n ≤ 2 ^ 47)
    (hw : ∀ i, i ≤ t → w i = i)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 t)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (t + 1))
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * t)) (hrcx : s.regs.rcx.toBitVec = po)
    (hm : s.dmem =⋆ CellsAt 4 po w n ⋆ F) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 548 ∧ OrbK s st.data ∧
      st.data.regs.rcx = s.regs.rcx ∧
      (st.data.dmem =⋆ CellsAt 4 po (fun i => (i : Int)) n ⋆ F)) ⟨s, A 541⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hc : (st.sf == st.of) = decide (n ≤ t + 1) := by
    simp (config := { zetaDelta := true }) only [st, v, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ae_u32, hr8, hrdx]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp <;> omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases h1 : n ≤ t + 1
  · simp only [hc, h1, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    rw [CellsAt.congr (fun i hi => hw i (by omega))] at hm
    exact hm
  · simp only [hc, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i va _
    have hva : va = BitVec.ofNat 32 (t + 2) := by
      simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ae_u32, hrax]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    clear_value va; subst hva
    obtain ⟨F1, hc1⟩ := CellsAt.load hm (show t + 1 < n by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hc1 ?_
      simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrcx, hrsi]
      rw [idx_addrK 1 (4 * t) (by omega), show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl,
        cellAddr, BitVec.add_assoc, show (4#64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
      congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
    have hdm' : dm = Mem.storeInt s.dmem (cellAddr 4 po (t + 1)) 4 ((t + 1 : Nat) : Int) := by
      rw [← hdm]
      refine nb_storeInt_congr ?_ ?_
      · simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrcx, hrsi]
        rw [idx_addrK 1 (4 * t) (by omega), show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl,
          cellAddr, BitVec.add_assoc, show (4#64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
        congr 2; omega
      · rw [ae_u32, hrdx, toInt_ofNat32 (by omega)]
    subst hdm'
    have hm2 := CellsAt.store hm (show t + 1 < n by omega) ((t + 1 : Nat) : Int)
    generalize Mem.storeInt _ _ _ _ = dm at hm2 ⊢
    sym =>
    kstep 1
    tactic =>
    rename_i v2 st2
    have hc2 : (st2.sf == st2.of) = decide (n ≤ t + 2) := by
      simp (config := { zetaDelta := true }) only [st2, v2, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ae_u32, hr8, setWidth_setWidth32]
      rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
      simp <;> omega
    clear_value st2 v2
    sym =>
    kstep 1
    tactic =>
    by_cases h2 : n ≤ t + 2
    · simp only [hc2, h2, decide_true, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
      rw [CellsAt.congr (fun i hi => ?_)] at hm2
      · exact hm2
      · simp only [upd]
        by_cases hh : i = t + 1
        · simp [hh]
        · rw [if_neg hh]; exact hw i (by omega)
    · simp only [hc2, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨F2, hc3⟩ := CellsAt.load hm2 (show t + 2 < n by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq hc3 ?_
        simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrcx, hrsi]
        rw [idx_addrK 1 (4 * t) (by omega), show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
          cellAddr, BitVec.add_assoc, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        congr 2; omega
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      generalize hdm : Mem.storeInt dm _ 4 _ = dm2
      have hdm' : dm2 = Mem.storeInt dm (cellAddr 4 po (t + 2)) 4 ((t + 2 : Nat) : Int) := by
        rw [← hdm]
        refine nb_storeInt_congr ?_ ?_
        · simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
            BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrcx, hrsi]
          rw [idx_addrK 1 (4 * t) (by omega), show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
            cellAddr, BitVec.add_assoc, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
          congr 2; omega
        · have e : (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 (t + 2))).toNat).toNat =
              t + 2 := by simp; omega
          rw [e, toInt_ofNat32 (by omega)]
      subst hdm'
      have hm3 := CellsAt.store hm2 (show t + 2 < n by omega) ((t + 2 : Nat) : Int)
      generalize Mem.storeInt _ _ _ _ = dm2 at hm3 ⊢
      sym =>
      kstep 1
      tactic =>
      refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
      rw [CellsAt.congr (fun i hi => ?_)] at hm3
      · exact hm3
      · simp only [upd]
        by_cases hh : i = t + 2
        · simp [hh]
        · rw [if_neg hh]
          by_cases hh' : i = t + 1
          · simp [hh']
          · rw [if_neg hh']; exact hw i (by omega)

theorem rt_jbe32 (m : Nat) (hm : m < 2 ^ 31) :
    ((((BitVec.ofNat 32 m - 2#32).toNat : Int) != ((BitVec.ofNat 32 m).toNat : Int) - ((2#32).toNat : Int)) ||
      (BitVec.ofNat 32 m - 2#32 == BitVec.zero 32)) = decide (m ≤ 2) := by
  by_cases h : m ≤ 2
  · rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> decide
  · have e : BitVec.ofNat 32 m - 2#32 = BitVec.ofNat 32 (m - 2) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    rw [e]
    have hz : (BitVec.ofNat 32 (m - 2) == BitVec.zero 32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e'
      have := congrArg BitVec.toNat e'; simp [BitVec.zero] at this; omega
    rw [hz, decide_eq_false h]
    simp only [BitVec.toNat_ofNat, Bool.or_false, bne_eq_false_iff_eq]
    omega

set_option maxHeartbeats 1000000 in
theorem orb_cmp (s : MachineData) (n : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1)) (Q : MachineState → Prop)
    (Ks : ∀ d, n ≤ 3 → OrbK s d → d.regs.rcx = s.regs.rcx → d.dmem = s.dmem →
      d.regs.rax.toBitVec.setWidth 32 = 0#32 → Eventually (step1 chunk025.toExecutable) Q ⟨d, A 536⟩)
    (Kv : ∀ d, 3 < n → d.regs = s.regs → d.zmms = s.zmms → d.dmem = s.dmem → d.rom = s.rom →
      d.df = s.df → Eventually (step1 chunk025.toExecutable) Q ⟨d, A 516⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 514⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hx : BitVec.ofNat 32 ((BitVec.ofNat 64 (s.regs.rax.toBitVec.toNat >>> 0)).toNat >>> 0) =
      BitVec.ofNat 32 (n - 1) := by
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hrax
  have hc : (st.cf || st.zf) = decide (n - 1 ≤ 2) := by
    simp (config := { zetaDelta := true }) only [st, v, hx]
    simp only [show ∀ x : BitVec 32, x.unsigned = (x.toNat : Int) from fun _ => rfl]
    exact rt_jbe32 (n - 1) (by omega)
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases h3 : n ≤ 3
  · simp only [hc, show n - 1 ≤ 2 by omega, decide_true, ↓reduceIte]
    sym =>
    kstep 3
    tactic =>
    exact Ks _ h3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (by
      show BitVec.setWidth 32 (BitVec.setWidth 64 (_ ^^^ _)) = _
      rw [BitVec.xor_self]; rfl)
  · simp only [hc, show ¬ n - 1 ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact Kv _ (by omega) rfl rfl rfl rfl rfl

theorem rt_and4 (n : Nat) (hn : n < 2 ^ 32) : n &&& 4294967292 = 4 * (n / 4) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 4 * (n / 4) = (n / 4) * 2 ^ 2 by omega, Nat.testBit_mul_two_pow,
    show n / 4 = n / 2 ^ 2 from rfl, Nat.testBit_div_two_pow,
    show (4294967292 : Nat) = (2 ^ 30 - 1) * 2 ^ 2 from rfl, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h : 2 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 2 + 2 = i by omega]
    by_cases h2 : i - 2 < 30
    · simp [h2]
    · simp only [h2, decide_false, Bool.and_false]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))]
  · simp [h]

set_option maxHeartbeats 1000000 in
theorem orb_exit (s : MachineData) (n : Nat) (hn : n < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (K0 : ∀ d, n % 4 = 0 → OrbK s d → d.regs.rcx = s.regs.rcx → d.dmem = s.dmem →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 548⟩)
    (K1 : ∀ d, n % 4 ≠ 0 → OrbK s d → d.regs.rcx = s.regs.rcx → d.dmem = s.dmem →
      d.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4)) →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 536⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 532⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i va _ vb _
  have h8 := congrArg BitVec.toNat hr8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at h8
  have hva : va = BitVec.ofNat 32 (4 * (n / 4)) := by
    simp (config := { zetaDelta := true }) only [va]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero,
      UInt64.toNat_toBitVec]
    rw [show s.regs.r8.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 64 % 2 ^ 32 = n by omega,
      show (4294967292 : Nat) % 2 ^ 32 = 4294967292 from rfl, rt_and4 n (by omega)]
    omega
  have hz : (vb == BitVec.zero 8) = decide (n % 4 = 0) := by
    simp (config := { zetaDelta := true }) only [vb]
    have e : BitVec.ofNat 8 ((BitVec.ofNat 64 (s.regs.r8.toBitVec.toNat >>> 0)).toNat >>> 0) &&& 3#8 =
        BitVec.ofNat 8 (n % 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftRight_zero, UInt64.toNat_toBitVec]
      rw [show (3 : Nat) % 2 ^ 8 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [e]
    by_cases h : n % 4 = 0
    · rw [h]; rfl
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; intro e'
      have := congrArg BitVec.toNat e'; simp [BitVec.zero] at this; omega
  clear_value va vb
  subst hva
  sym =>
  kstep 1
  tactic =>
  by_cases h4 : n % 4 = 0
  · simp only [hz, h4, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K0 _ h4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  · simp only [hz, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K1 _ h4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (setWidth_setWidth32 _)

/-- The scalar tail from index 536: cells `t`, `t + 1`, `t + 2` (as far as `n`). -/
theorem orb_tail (s : MachineData) (po : BitVec 64) (n t : Nat) (w : Nat → Int) (F : Mem 64 → Prop)
    (ht : t < n) (ht3 : n ≤ t + 3) (hn : n < 2 ^ 31) (hpo : po.toNat + 4 * n ≤ 2 ^ 47)
    (hw : ∀ i, i < t → w i = i)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 t)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hrcx : s.regs.rcx.toBitVec = po)
    (hm : s.dmem =⋆ CellsAt 4 po w n ⋆ F) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 548 ∧ OrbK s st.data ∧
      st.data.regs.rcx = s.regs.rcx ∧
      (st.data.dmem =⋆ CellsAt 4 po (fun i => (i : Int)) n ⋆ F)) ⟨s, A 536⟩ := by
  refine eventually_trans _ _ _ _ (orb_ta s po n t w F ht hn hpo hrax hrcx hm)
    fun σ ⟨hpc, k1, kc, ka, hsi, hm1⟩ => ?_
  obtain ⟨s1, pc1⟩ := σ
  simp only at hpc k1 kc ka hsi hm1
  subst hpc
  refine eventually_trans _ _ _ _ (orb_tl s1 t (by rw [ka]; exact hrax))
    fun σ ⟨hpc, v, hd, hv⟩ => ?_
  obtain ⟨s2, pc2⟩ := σ
  simp only at hpc hd hv
  subst hpc hd
  refine eventually_weaken _ _ _ _ (fun σ ⟨hpc, k3, kc3, hm3⟩ => ⟨hpc, k1.trans ⟨k3.rsp, k3.df, k3.rbx, k3.rbp, k3.r12,
      k3.r13, k3.r14, k3.r15, k3.r8, k3.rom⟩, kc3.trans kc, hm3⟩)
    (orb_tb _ po n t (upd w t (t : Int)) F ht ht3 hn hpo ?_ (by rw [ka]; exact hrax) hv
      (by rw [k1.r8]; exact hr8) hsi (by rw [kc]; exact hrcx) hm1)
  intro i hi
  simp only [upd]
  by_cases hh : i = t
  · simp [hh]
  · rw [if_neg hh]; exact hw i (by omega)

theorem orb_bytes_cells (po : BitVec 64) (w : Nat → Int) (n : Nat) (hn : n < 2 ^ 31)
    {F : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ Eq ((cellBytes 4 w n).At po) ⋆ F) ↔ (m =⋆ CellsAt 4 po w n ⋆ F) := by
  rw [CellsAt.eq_bytes 4 po w n (by omega)]

/-- **Indices 514 to 548**: `orbits[i] = i` for `i < n` (vector loop for `n ≥ 4`, then the scalar
tail; `n ≤ 3` goes straight to the tail). -/
theorem orb_seg (s : MachineData) (po : BitVec 64) (n : Nat) (v : Nat → Int) (F : Mem 64 → Prop)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) (hpo : po.toNat + 4 * n ≤ 2 ^ 47)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1))
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hrcx : s.regs.rcx.toBitVec = po)
    (hrom : s.rom = sparseImage.romMem) (hab : Absent nautyRoA 64 s.dmem)
    (hm : s.dmem =⋆ CellsAt 4 po v n ⋆ F) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 548 ∧ OrbK s st.data ∧
      st.data.regs.rcx = s.regs.rcx ∧
      (st.data.dmem =⋆ CellsAt 4 po (fun i => (i : Int)) n ⋆ F)) ⟨s, A 514⟩ := by
  refine orb_cmp s n hn0 hn hrax _ (fun d h3 hK hcx hdm hax => ?_) (fun d h3 hr hz hdm hro hdf => ?_)
  · refine eventually_weaken _ _ _ _ (fun σ ⟨hpc, k, kc, hm'⟩ => ⟨hpc, hK.trans k, kc.trans hcx, hm'⟩)
      (orb_tail d po n 0 v F hn0 (by omega) hn hpo (fun i hi => absurd hi (by omega)) hax
        (by rw [hK.r8]; exact hr8) (by rw [hcx]; exact hrcx) (by rw [hdm]; exact hm))
  · have hK0 : OrbK s d := ⟨by rw [hr], hdf, by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr],
      by rw [hr], by rw [hr], hro⟩
    refine eventually_trans _ _ _ _ (orb_setup d po n v F (by omega) hn hpo (by rw [hr]; exact hr8)
      (by rw [hr]; exact hrcx) (by rw [hro]; exact hrom) (by rw [hdm]; exact hab)
      (by rw [hdm]; exact (orb_bytes_cells po v n hn).2 hm)) fun σ ⟨hpc, hI, k1⟩ => ?_
    obtain ⟨s1, pc1⟩ := σ
    simp only at hpc hI k1
    subst hpc
    refine eventually_trans _ _ _ _ (orb_loop po n v F s1 hn hpo _ 0 s1 rfl (by omega) hI
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) fun σ ⟨hpc, hI2, k2⟩ => ?_
    obtain ⟨s2, pc2⟩ := σ
    simp only at hpc hI2 k2
    subst hpc
    have hK2 : OrbK s s2 := hK0.trans (k1.trans k2)
    have hr8' : s2.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [hK2.r8]; exact hr8
    have hmc := (orb_bytes_cells po _ n hn).1 hI2.mem
    refine orb_exit s2 n hn hr8' _ (fun e h4 hK hcx hdm => ?_) (fun e h4 hK hcx hdm hax => ?_)
    · refine .done _ ⟨rfl, hK2.trans hK, ?_, ?_⟩
      · show e.regs.rcx = s.regs.rcx
        rw [hcx]; apply UInt64.eq_of_toBitVec_eq; rw [hI2.rcx, hrcx]
      · show (CellsAt 4 po (fun i => (i : Int)) n ⋆ F) e.dmem
        rw [hdm, CellsAt.congr (vs := fun i => (i : Int)) (ws := orbW v (n / 4)) (fun i hi => ?_)]
        · exact hmc
        · simp only [orbW]; rw [if_pos (by omega)]
    · refine eventually_weaken _ _ _ _ (fun σ ⟨hpc, k, kc, hm'⟩ =>
        ⟨hpc, (hK2.trans hK).trans k, ?_, hm'⟩)
        (orb_tail e po n (4 * (n / 4)) (orbW v (n / 4)) F (by omega) (by omega) hn hpo
          (fun i hi => by simp only [orbW]; rw [if_pos hi]) hax (by rw [hK.r8]; exact hr8')
          (by rw [hcx]; exact hI2.rcx) (by rw [hdm]; exact hmc))
      rw [kc, hcx]; apply UInt64.eq_of_toBitVec_eq; rw [hI2.rcx, hrcx]

end
end Track4.Sp.Fn.NautyBody
