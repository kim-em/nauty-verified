import Track4.Fn.T3Nvw.Swar

/-!
# `t3_nvw`: storing a full chunk (directives 94..96 and 119..121)

`add rsi, r11` (the ASCII bias), `mov %rsi, (%r9)`, `add $8, %r9`.
-/

namespace Track3.Nvw
open Kraken (WellFormedLayout Layout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell)
open Track4.IO
open Track4.Fn (lsd ovw nvw_swap nvw_rot3 ofNat_toNat_u64 ofNat_toNat_bv ofInt_zero64 ofInt_disp_zero)
open Track3.NvWrite (Hid Fx Fr bv_ofNat_toNat bv_mul bv_add bv_ushr at_eq)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

theorem ovw_length (B D : List UInt8) (P : Nat) (h : P + D.length ≤ B.length) :
    (ovw B P D).length = B.length := by
  unfold ovw; simp; omega

/-- What the output so far is: the first `P + n` bytes after storing `D` at `P`. -/
theorem ovw_take (B D : List UInt8) (P n : Nat) (hn : n ≤ D.length) (h : P + D.length ≤ B.length) :
    (ovw B P D).take (P + n) = B.take P ++ D.take n := by
  unfold ovw
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega), List.length_take,
    Nat.min_eq_left (by omega), show P + n - P = n by omega, List.take_append_of_le_length (by omega)]

theorem bsr_pow (j : Nat) (hj : j < 64) :
    63#64 - (BitVec.ofNat 64 (2 ^ j)).clz = BitVec.ofNat 64 j := by
  have hp : (BitVec.ofNat 64 (2 ^ j)).toNat = 2 ^ j :=
    bv_ofNat_toNat _ (Nat.pow_lt_pow_right (by decide) hj)
  have hne : BitVec.ofNat 64 (2 ^ j) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hp] at this; simp at this
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hne
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := BitVec.ofNat 64 (2 ^ j))
  rw [hp] at h1 h2
  have e1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  have e2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  have : (BitVec.ofNat 64 (2 ^ j)).clz.toNat < 2 ^ 64 := BitVec.isLt _
  omega

theorem and56_bv (j : Nat) (hj : j < 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j) &&& 56#32) = BitVec.ofNat 64 (8 * (j / 8)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show j % 2 ^ 64 % 2 ^ 32 = j by omega, show 56 % 2 ^ 32 = 56 by decide, and56 j hj]

theorem shr3_bv (z : Nat) (hz : z ≤ 7) :
    BitVec.setWidth 64 ((BitVec.ofNat 32 (8 * z)).ushiftRight 3) = BitVec.ofNat 64 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem neg_and (j o : Nat) (ho : o % 2 = 1) (h : 2 ^ j * o < 2 ^ 64) :
    -BitVec.ofNat 64 (2 ^ j * o) &&& BitVec.ofNat 64 (2 ^ j * o) = BitVec.ofNat 64 (2 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.and_comm,
    lowbit j o ho h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
      (by omega)) h)]

section
variable {kq kh kt kc km kd kw kM kA kp kr : Int64}
  [WellFormedLayout (nvwProgK kq kh kt kc km kd kw kM kA kp kr)]
local notation "NP" => nvwProgK kq kh kt kc km kd kw kM kA kp kr
local notation "nA " k:max => nvA kq kh kt kc km kd kw kM kA kp kr k

set_option maxHeartbeats 4000000 in
theorem v_mid (d : MachineData) (y P L KA : Nat) (hy : y < 100000000) (hP : P + 8 ≤ 65536)
    (hKA : KA = 3472328296227680304) (hkA : d.regs.r11.toBitVec = BitVec.ofNat 64 KA)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 (SW y))
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P)
    (B : List UInt8) (hb : B.length = 65536) (R : Mem 64 → Prop)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ R)) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fk d d' → d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 →
      d'.regs.r11 = d.regs.r11 →
      d'.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 (P + 8) →
      (d'.dmem =⋆ cell 8 outlenA L ⋆ (Eq ((ovw B P (lpad 8 y).reverse).At outbufA) ⋆ R)) →
      SameKeys d.dmem d'.dmem →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 97⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 94⟩ := by
  have h1 := nvw_swap hm
  have hF := bytes_focus h1 P 8 (by omega) (by omega)
  have hAW : Int.toBytes 8 (BitVec.ofNat 64 (SW y + KA)).toInt = (lpad 8 y).reverse := by
    subst hKA; exact AW_bytes y hy
  have hA8 : ((lpad 8 y).reverse).length = 8 := by rw [List.length_reverse, lpad_length]
  have hs1 := bytes_store h1 P (lpad 8 y).reverse (by omega) (by omega)
  have hk1 := bytes_sameKeys h1 P (lpad 8 y).reverse (by omega) (by omega)
  rw [hA8] at hs1
  change d.dmem.storeBytes _ _ =⋆ Eq ((ovw B P (lpad 8 y).reverse).At outbufA) ⋆ _ at hs1
  generalize hM1 : d.dmem.storeBytes (outbufA + BitVec.ofNat 64 P) (lpad 8 y).reverse = m1 at hs1 hk1
  have hKA64 : KA < 2 ^ 64 := by subst hKA; decide
  have hv : BitVec.ofNat 64 ((BitVec.ofNat 64 KA).toNat + (BitVec.ofNat 64 (SW y)).toNat) =
      BitVec.ofNat 64 (SW y + KA) := by
    rw [bv_ofNat_toNat _ hKA64, bv_ofNat_toNat _ (SW_lt y), Nat.add_comm]
  have hS : Mem.storeInt d.dmem (outbufA + BitVec.ofNat 64 P) 8 (BitVec.ofNat 64 (SW y + KA)).toInt = m1 := by
    rw [← hM1, ← hAW]; rfl
  sym =>
  kstep 1
  tactic =>
  nws [hrsi, hkA, hv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr
    rw [hr9]
  case h_len => tactic => simp; omega
  kstep 0
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.setWidth_eq, hr9, hS]
  sym => kstep 1; tactic =>
  nws [hr9]
  have hadr : BitVec.ofNat 64 (4325728 + P) + BitVec.ofInt 64 (Int64.toInt 0) = outbufA + BitVec.ofNat 64 P := by
    rw [ofInt_disp_zero, BitVec.add_zero]; exact (bv_add _ _).symm
  have h9 : BitVec.ofNat 64 (8 + (BitVec.ofNat 64 (4325728 + P)).toNat) = outbufA + BitVec.ofNat 64 (P + 8) := by
    rw [bv_ofNat_toNat _ (by omega), show 8 + (4325728 + P) = 4325728 + (P + 8) by omega]
    exact (bv_add _ _).symm
  refine K.out _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl rfl h9 ?_ ?_
  · dsimp only
    rw [hadr, hS]; exact nvw_swap hs1
  · dsimp only
    rw [hadr, hS]; exact hk1

set_option maxHeartbeats 4000000 in
theorem v_low (d : MachineData) (y P L KA : Nat) (hy : y < 100000000) (hP : P + 8 ≤ 65536)
    (hKA : KA = 3472328296227680304) (hkA : d.regs.r11.toBitVec = BitVec.ofNat 64 KA)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 (SW y))
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P)
    (B : List UInt8) (hb : B.length = 65536) (R : Mem 64 → Prop)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ R)) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fk d d' → d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 →
      d'.regs.r11 = d.regs.r11 →
      d'.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 (P + 8) →
      (d'.dmem =⋆ cell 8 outlenA L ⋆ (Eq ((ovw B P (lpad 8 y).reverse).At outbufA) ⋆ R)) →
      SameKeys d.dmem d'.dmem →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 122⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 119⟩ := by
  have h1 := nvw_swap hm
  have hF := bytes_focus h1 P 8 (by omega) (by omega)
  have hAW : Int.toBytes 8 (BitVec.ofNat 64 (SW y + KA)).toInt = (lpad 8 y).reverse := by
    subst hKA; exact AW_bytes y hy
  have hA8 : ((lpad 8 y).reverse).length = 8 := by rw [List.length_reverse, lpad_length]
  have hs1 := bytes_store h1 P (lpad 8 y).reverse (by omega) (by omega)
  have hk1 := bytes_sameKeys h1 P (lpad 8 y).reverse (by omega) (by omega)
  rw [hA8] at hs1
  change d.dmem.storeBytes _ _ =⋆ Eq ((ovw B P (lpad 8 y).reverse).At outbufA) ⋆ _ at hs1
  generalize hM1 : d.dmem.storeBytes (outbufA + BitVec.ofNat 64 P) (lpad 8 y).reverse = m1 at hs1 hk1
  have hKA64 : KA < 2 ^ 64 := by subst hKA; decide
  have hv : BitVec.ofNat 64 ((BitVec.ofNat 64 KA).toNat + (BitVec.ofNat 64 (SW y)).toNat) =
      BitVec.ofNat 64 (SW y + KA) := by
    rw [bv_ofNat_toNat _ hKA64, bv_ofNat_toNat _ (SW_lt y), Nat.add_comm]
  have hS : Mem.storeInt d.dmem (outbufA + BitVec.ofNat 64 P) 8 (BitVec.ofNat 64 (SW y + KA)).toInt = m1 := by
    rw [← hM1, ← hAW]; rfl
  sym =>
  kstep 1
  tactic =>
  nws [hrsi, hkA, hv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr
    rw [hr9]
  case h_len => tactic => simp; omega
  kstep 0
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.setWidth_eq, hr9, hS]
  sym => kstep 1; tactic =>
  nws [hr9]
  have hadr : BitVec.ofNat 64 (4325728 + P) + BitVec.ofInt 64 (Int64.toInt 0) = outbufA + BitVec.ofNat 64 P := by
    rw [ofInt_disp_zero, BitVec.add_zero]; exact (bv_add _ _).symm
  have h9 : BitVec.ofNat 64 (8 + (BitVec.ofNat 64 (4325728 + P)).toNat) = outbufA + BitVec.ofNat 64 (P + 8) := by
    rw [bv_ofNat_toNat _ (by omega), show 8 + (4325728 + P) = 4325728 + (P + 8) by omega]
    exact (bv_add _ _).symm
  refine K.out _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl rfl h9 ?_ ?_
  · dsimp only
    rw [hadr, hS]; exact nvw_swap hs1
  · dsimp only
    rw [hadr, hS]; exact hk1
set_option maxHeartbeats 4000000 in
theorem v_lead_tail (d : MachineData) (x P L KA z : Nat) (hz : z ≤ 7) (hP : P + 8 ≤ 65536)
    (hrdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 (AW x / 2 ^ (8 * z)))
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * z))
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P)
    (B : List UInt8) (hb : B.length = 65536) (R : Mem 64 → Prop)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ R)) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fk d d' → d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 →
      d'.regs.rsi = d.regs.rsi → d'.regs.r11 = d.regs.r11 →
      d'.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 (P + (8 - z)) →
      (d'.dmem =⋆ cell 8 outlenA L ⋆ (Eq ((ovw B P (Int.toBytes 8
        (BitVec.ofNat 64 (AW x / 2 ^ (8 * z))).toInt)).At outbufA) ⋆ R)) →
      SameKeys d.dmem d'.dmem →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 70⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 66⟩ := by
  have h1 := nvw_swap hm
  have hF := bytes_focus h1 P 8 (by omega) (by omega)
  generalize hD : Int.toBytes 8 (BitVec.ofNat 64 (AW x / 2 ^ (8 * z))).toInt = D
  have hA8 : D.length = 8 := by rw [← hD]; exact Int.toBytes_length _ _
  have hs1 := bytes_store h1 P D (by omega) (by omega)
  have hk1 := bytes_sameKeys h1 P D (by omega) (by omega)
  change d.dmem.storeBytes _ _ =⋆ Eq ((ovw B P D).At outbufA) ⋆ _ at hs1
  generalize hM1 : d.dmem.storeBytes (outbufA + BitVec.ofNat 64 P) D = m1 at hs1 hk1
  have hS : Mem.storeInt d.dmem (outbufA + BitVec.ofNat 64 P) 8
      (BitVec.ofNat 64 (AW x / 2 ^ (8 * z))).toInt = m1 := by
    rw [← hM1, ← hD]; rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr
    rw [hr9]
  case h_len => tactic => simp; omega
  kstep 0
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.setWidth_eq, hr9, hrdi]
  have hrcxn : d.regs.rcx.toNat = 8 * z := by
    show d.regs.rcx.toBitVec.toNat = _; rw [hrcx]; exact bv_ofNat_toNat _ (by omega)
  sym => kstep 1; tactic =>
  nws [hrcxn, shr3_bv z hz]
  sym => kstep 1; tactic =>
  nws [hr9]
  sym => kstep 1; tactic =>
  nws []
  have hadr : BitVec.ofNat 64 (4325728 + P) + BitVec.ofInt 64 (Int64.toInt 0) = outbufA + BitVec.ofNat 64 P := by
    rw [ofInt_disp_zero, BitVec.add_zero]; exact (bv_add _ _).symm
  have h9 : BitVec.ofNat 64 (8 + (BitVec.ofNat 64 (4325728 + P) - BitVec.ofNat 64 z).toNat) =
      outbufA + BitVec.ofNat 64 (P + (8 - z)) := by
    rw [bv_sub _ _ (by omega) (by omega), bv_ofNat_toNat _ (by omega), show outbufA = BitVec.ofNat 64 4325728 from rfl,
      bv_add]
    congr 1; omega
  refine K.out _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl rfl rfl h9 ?_ ?_
  · dsimp only
    rw [hadr, hS, hD]; exact nvw_swap hs1
  · dsimp only
    rw [hadr, hS]; exact hk1

set_option maxHeartbeats 4000000 in
theorem v_lead (d : MachineData) (x P L KA : Nat) (hx1 : 1 ≤ x) (hx : x < 100000000) (hP : P + 8 ≤ 65536)
    (hKA : KA = 3472328296227680304) (hkA : kA.toBitVec = BitVec.ofNat 64 KA)
    (hrdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 (SW x))
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P)
    (B : List UInt8) (hb : B.length = 65536) (R : Mem 64 → Prop)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ R)) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fk d d' → d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 →
      d'.regs.rsi = d.regs.rsi → d'.regs.r11.toBitVec = BitVec.ofNat 64 KA →
      d'.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 (P + (lsd x).length) →
      (d'.dmem =⋆ cell 8 outlenA L ⋆ (Eq ((ovw B P (Int.toBytes 8
        (BitVec.ofNat 64 (AW x / 2 ^ (8 * (8 - (lsd x).length)))).toInt)).At outbufA) ⋆ R)) →
      SameKeys d.dmem d'.dmem →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 70⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 58⟩ := by
  obtain ⟨j, o, ho, hSW, hj1, hj2⟩ := SW_low x hx1 hx
  have hlt : 2 ^ j * o < 2 ^ 64 := hSW ▸ SW_lt x
  have hrdi' : d.regs.rdi.toBitVec = BitVec.ofNat 64 (2 ^ j * o) := hSW ▸ hrdi
  have hn := lsd_n x hx1 hx
  have hj : j < 64 := by omega
  sym =>
  kstep 1
  tactic =>
  nws [hrdi']
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hrdi', neg_and j o ho hlt]
  have hz : (BitVec.ofNat 64 (2 ^ j) == 0) = false := by
    have hp : (BitVec.ofNat 64 (2 ^ j)).toNat = 2 ^ j :=
      bv_ofNat_toNat _ (Nat.pow_lt_pow_right (by decide) hj)
    have hne : BitVec.ofNat 64 (2 ^ j) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [hp] at this; simp at this
    exact beq_false_of_ne hne
  sym => kstep 1; tactic =>
  nws [hz, bsr_pow j hj]
  sym => kstep 1; tactic =>
  nws [and56_bv j hj]
  have hKA64 : KA < 2 ^ 64 := by subst hKA; decide
  have hv : BitVec.ofNat 64 ((BitVec.ofNat 64 KA).toNat + (BitVec.ofNat 64 (SW x)).toNat) =
      BitVec.ofNat 64 (SW x + KA) := by
    rw [bv_ofNat_toNat _ hKA64, bv_ofNat_toNat _ (SW_lt x), Nat.add_comm]
  sym => kstep 1; tactic =>
  nws [hkA]
  sym => kstep 1; tactic =>
  nws [hrdi, hv]
  have hjz : j / 8 = 8 - (lsd x).length := by omega
  have hcnt : (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * (8 - (lsd x).length)))).toNat &&& 63 =
      8 * (8 - (lsd x).length) := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hlt64 : 8 * (8 - (lsd x).length) < 64 := by omega
  have e1 : (8 * (8 - (lsd x).length) == 1) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  sym => kstep 1; tactic =>
  nws [hjz, hcnt, hlt64, e1]
  by_cases hn8 : (lsd x).length = 8
  · have e0 : (8 * (8 - (lsd x).length) == 0) = true := by simp [hn8]
    simp only [e0, ↓reduceIte]
    refine v_lead_tail _ x P L KA (8 - (lsd x).length) (by omega) hP ?_ ?_ ?_ B hb R ?_ Q
      ⟨fun d' hk h8 h10 hsi h11 h9 hm' hsk => ?_⟩
    · show BitVec.ofNat 64 (SW x + KA) = _
      rw [hn8, hKA, Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; simp only [AW]
    · rfl
    · exact hr9
    · exact hm
    · exact K.out d' ⟨hk.rsp, hk.df, hk.rom, hk.saved⟩ h8 h10 hsi (by rw [h11])
        (by rw [h9]; congr 2; omega) hm' hsk
  · have e0 : (8 * (8 - (lsd x).length) == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [e0, ↓reduceIte, Bool.false_eq_true]
    intro af of
    have hsh : (BitVec.ofNat 64 (SW x + KA)).ushiftRight (8 * (8 - (lsd x).length)) =
        BitVec.ofNat 64 (AW x / 2 ^ (8 * (8 - (lsd x).length))) := by
      rw [bv_ushr _ _ (by have := AW_lt x; subst hKA; unfold AW at this; omega), hKA]; simp only [AW]
    refine v_lead_tail _ x P L KA (8 - (lsd x).length) (by omega) hP ?_ ?_ ?_ B hb R ?_ Q
      ⟨fun d' hk h8 h10 hsi h11 h9 hm' hsk => ?_⟩
    · exact hsh
    · rfl
    · exact hr9
    · exact hm
    exact K.out d' ⟨hk.rsp, hk.df, hk.rom, hk.saved⟩ h8 h10 hsi (by rw [h11])
      (by rw [h9]; congr 2; omega) hm' hsk

end
end Track3.Nvw
