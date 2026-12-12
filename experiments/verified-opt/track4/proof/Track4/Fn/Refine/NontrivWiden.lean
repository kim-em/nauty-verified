import Track4.Fn.Refine.NontrivMem

/-!
# The nontrivial pass: widening the count window

The member loop after a member's count `c` (`ebx`): `rbp = &bucket[c]`; if `c < bmin`
(`r12d`) the `call memset(&bucket[c], 0, 4 (bmin - c))` at `L408161` and `bmin = c`; if
`c > bmax` (`ecx`) the `call memset(&bucket[bmax + 1], 0, 4 (c - bmax))` at `L4081a8` and
`bmax = c`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

theorem nt_ckpt {exe : Kraken.Executable Instr ConstExpr} {Q : MachineState → Prop}
    {d : MachineData} {pc : Int64} (h : ∀ s', s' = d → Eventually (step1 exe) Q ⟨s', pc⟩) :
    Eventually (step1 exe) Q ⟨d, pc⟩ := h d rfl

/-- The frame at the first `call memset`: `0x24 = bmax`, `0x20 = bmin - 1`,
`0x1c = bmin - 1 - c`. -/
def ntVc (V : BV) (c lo hi : Nat) : BV :=
  { V with fr := setF (setF (setF V.fr .s24 (BitVec.ofNat 32 hi).toInt) .s20 (BitVec.ofNat 32 (lo - 1)).toInt) .s1c (BitVec.ofNat 32 (lo - 1 - c)).toInt }

/-- At `memset`'s entry from the `call` at `L408161` (return address `ra`): the window
`bucket[c, bmin)` split out, its address, `0` and its length in bytes. -/
structure B242 (P : RP) (V : BV) (c lo hi : Nat) (ra : Int64) (s s1 : MachineData) : Prop where
  rbp : s1.regs.rbp.toBitVec = cellAddr 4 P.pB c
  rsp : s1.regs.rsp.toBitVec = P.r - 256#64
  df : s1.df = s.df
  rom : s1.rom = s.rom
  abs : Absent bitTbl 512 s1.dmem
  mem : s1.dmem =⋆ RetCell ra s1.regs.rsp.toBitVec ⋆ (Reserve 0 s1.regs.rsp.toBitVec ⋆
    (CellsAt 4 (cellAddr 4 P.pB c) (fun x => V.bk (c + x)) (lo - c) ⋆ ntWin P (ntVc V c lo hi) c (lo - c)))
  rdi : s1.regs.rdi.toBitVec = cellAddr 4 P.pB c
  rsi : s1.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s1.regs.rdx.toBitVec.toNat = 4 * (lo - c)
  regs : RegK [.rax, .rdx, .rsi, .rdi, .rsp, .rbp, .r9, .r11] s s1

/-- `L408101` to `L408184` when `bmin ≤ c`: `rbp = &bucket[c]`. -/
structure B237a (P : RP) (c : Nat) (s s1 : MachineData) : Prop where
  dmem : s1.dmem = s.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rdi, .rbp] s s1
  rbp : s1.regs.rbp.toBitVec = cellAddr 4 P.pB c

theorem nt_lea_m1 (x : BitVec 64) {k : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 k) (hk : 1 ≤ k)
    (hk2 : k < 2 ^ 32) :
    BitVec.setWidth 32 (x + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt (-1))) =
      BitVec.ofNat 32 (k - 1) := by
  have e0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [e0, BitVec.add_zero, e1, BitVec.setWidth_add _ _ (by omega), h,
    show BitVec.setWidth 32 (-1#64) = -1#32 from rfl,
    show k = (k - 1) + 1 by omega, BitVec.ofNat_add, show k - 1 + 1 - 1 = k - 1 by omega,
    BitVec.add_assoc, show (BitVec.ofNat 32 1) + -1#32 = 0#32 from rfl, BitVec.add_zero]

theorem nt_o32 (k : Nat) : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 k).toNat).toNat =
    BitVec.ofNat 32 k := by
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, nt_sw32]

theorem nt_r32 {k : Nat} (h : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 k).toNat) = BitVec.ofNat 64 k := by
  simp only [BitVec.ofNat_toNat, nt_sw32]; exact nt_sw64 h

theorem nt_lea44 (k : Nat) (h : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofInt 64 0 + BitVec.ofNat 64 k * BitVec.ofInt 64 ((4 : Nat) : Int) +
      BitVec.ofInt 64 (Int64.toInt 4)) = BitVec.ofNat 64 (4 * k + 4) := by
  have e0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have e4 : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := rfl
  have e4' : BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 := rfl
  rw [e0, e4, e4', BitVec.setWidth_eq, BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega


theorem nt_rdi260 {lo c : Nat} (h : c < lo) (hlo : lo < 2 ^ 31) :
    BitVec.setWidth 64 ((-BitVec.ofNat 64 (lo - 1 - c)) <<< 2 + BitVec.ofNat 64 lo * BitVec.ofInt 64 ((4 : Nat) : Int) +
      BitVec.ofInt 64 (Int64.toInt (-4))) = BitVec.ofNat 64 (4 * c) := by
  have e4 : BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 := rfl
  have em4 : BitVec.ofInt 64 (Int64.toInt (-4)) = -4#64 := rfl
  rw [e4, em4, BitVec.setWidth_eq, BitVec.shiftLeft_eq_mul_twoPow]
  have e2 : BitVec.twoPow 64 2 = 4#64 := rfl
  rw [e2]
  obtain ⟨k, rfl⟩ : ∃ k, lo = k + c + 1 := ⟨lo - 1 - c, by omega⟩
  rw [show k + c + 1 - 1 - c = k by omega, show k + c + 1 = k + (c + 1) by omega, BitVec.ofNat_add,
    BitVec.ofNat_add c 1, show (4 * c) = c * 4 by omega]
  have e : BitVec.ofNat 64 (c * 4) = BitVec.ofNat 64 c * 4#64 := by rw [BitVec.ofNat_mul]
  rw [e]
  simp only [BitVec.add_mul, BitVec.neg_mul]
  rw [show BitVec.ofNat 64 1 * 4#64 = 4#64 from rfl]
  generalize BitVec.ofNat 64 k * 4#64 = A
  generalize BitVec.ofNat 64 c * 4#64 = B
  rw [← BitVec.add_assoc (-A), BitVec.add_left_neg, BitVec.zero_add,
    BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L408112` (`c < bmin`) to the first `call memset`. -/
theorem nt_b242 (P : RP) (V : BV) (c lo hi : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hcl : c < lo) (hlo : lo ≤ P.n) (hhi : hi ≤ P.n)
    (h08 : BitVec.ofInt 64 (V.fr .s08) = P.pB)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 4 P.pB c)
    (hk : ∀ s1 : MachineData, B242 P V c lo hi (refineProg.toExecutable.addrOf 264) s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 264 + -26726⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 242⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero]
  rw [nt_lea_m1 _ hr12 (by omega) (by omega), nt_sw64 (show lo - 1 < 2 ^ 32 by omega)]
  sym =>
  kstep 1
  tactic =>
  obtain ⟨F24, hF24⟩ := fr_load hm .s24
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF24 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  simp only [nt_u32, hrcx] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with fr := setF V.fr .s24 (BitVec.ofNat 32 hi).toInt }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_fst hm habs .s24 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  try simp only [nt_u32, nt_sw32, nt_sw64 (show lo - 1 < 2 ^ 32 by omega)]
  obtain ⟨F20, hF20⟩ := fr_load hm1 .s20
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF20 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  rw [nt_o32] at hdm
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P { V with fr := setF (setF V.fr .s24 (BitVec.ofNat 32 hi).toInt) .s20 (BitVec.ofNat 32 (lo - 1)).toInt }) ∧
      Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_fst hm1 habs1 .s20 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  rename_i v9 s9
  have hv9 : v9 = BitVec.ofNat 32 (lo - 1 - c) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_sw32, nt_u32, hrbx,
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]
    exact nt_sub32 (a := lo - 1) (b := c) (by omega) (by omega)
  clear_value v9 s9
  subst hv9
  simp only [nt_sw64 (show lo - 1 - c < 2 ^ 32 by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i v1 s1
  have hv1 : v1 = BitVec.ofNat 32 c - BitVec.ofNat 32 lo := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, hrbx, hr12]
  clear_value v1
  subst hv1
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, nt_sw32]
  obtain ⟨F1c, hF1c⟩ := fr_load hm2 .s1c
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1c ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm3
  rw [nt_o32] at hdm
  obtain ⟨hm3, habs3⟩ : (dm3 =⋆ Body P (ntVc V c lo hi)) ∧ Absent bitTbl 512 dm3 := by
    rw [← hdm]
    exact nt_fst hm2 habs2 .s1c (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero]
  rw [nt_r32 (show lo - 1 - c < 2 ^ 32 by omega), nt_lea44 _ (by omega)]
  have hge : (s1.sf == s1.of) = false := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hr12]
    rw [cond_ge32, toInt_ofNat32 (show c < 2 ^ 31 by omega), toInt_ofNat32 (show lo < 2 ^ 31 by omega)]
    simp only [decide_eq_false_iff_not]; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hge, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i vn sn
  have hvn : vn = -BitVec.ofNat 64 (lo - 1 - c) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value vn sn
  subst hvn
  sym =>
  kstep 1
  tactic =>
  rename_i vx afx
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx
  subst hvx
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, ofNat_toNat_bv]
  intro af2
  intro ofl2
  sym =>
  kstep 1
  tactic =>
  rename_i v2 s2
  have hv2 : v2 = BitVec.ofNat 32 c - BitVec.ofNat 32 lo := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, hrbx, hr12]
  clear_value v2
  subst hv2
  have hge2 : (s2.sf == s2.of) = false := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hr12]
    rw [cond_ge32, toInt_ofNat32 (show c < 2 ^ 31 by omega), toInt_ofNat32 (show lo < 2 ^ 31 by omega)]
    simp only [decide_eq_false_iff_not]; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hge2, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, hr12, nt_sext lo (by omega)]
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero]
  have hcond : ((BitVec.ofNat 32 c - BitVec.ofNat 32 lo).msb == ((BitVec.ofNat 32 c - BitVec.ofNat 32 lo).toInt !=
      (BitVec.ofNat 32 c).toInt - (BitVec.ofNat 32 lo).toInt)) = false := by
    rw [cond_ge32, toInt_ofNat32 (show c < 2 ^ 31 by omega), toInt_ofNat32 (show lo < 2 ^ 31 by omega)]
    simp only [decide_eq_false_iff_not]; omega
  rename_i vd vr
  have hvr : vr = (-BitVec.ofNat 64 (lo - 1 - c)) <<< 2 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hr12, hcond, Bool.false_eq_true, ↓reduceIte]
  have hvd : vd = BitVec.ofNat 64 (4 * (lo - 1 - c) + 4) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hr12, hcond, Bool.false_eq_true, ↓reduceIte]
  clear_value vd vr
  subst hvd hvr
  rw [nt_rdi260 (by omega) (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i vx2 afx2
  have hvx2 : vx2 = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx2
  subst hvx2
  obtain ⟨F08, hF08⟩ := fr_load hm3 .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF08 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, ntVc, Track4.NautyState.setF, reduceCtorEq, ↓reduceIte, h08]
  rw [show P.pB + BitVec.ofNat 64 (4 * c) = cellAddr 4 P.pB c from rfl]
  obtain ⟨bs, hbl, hbs⟩ := Owned.elim (show dm3 =⋆ Owned 8 (P.r - 256#64) ⋆ _ by
    rw [nt_body_win P _ (show c + (lo - c) ≤ P.n + 2 by omega)] at hm3; exact hm3)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hbs ?_
    kaddr; rw [hrsp]; bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  rename_i vsp
  have hvsp : vsp = P.r - 256#64 := by
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      ofNat_toNat_bv, BitVec.setWidth_eq]
    rw [hrsp]; bv_omega
  clear_value vsp
  subst hvsp
  have hm4 := nt_push hm3 habs3 (show c + (lo - c) ≤ P.n + 2 by omega) (P.r - 256#64) rfl
    (refineProg.toExecutable.addrOf 264) _ rfl
  exact hk'.out _ ⟨hrbp, rfl, rfl, rfl, hm4.2, hm4.1, rfl, rfl, by simp; omega, by regk⟩

set_option maxHeartbeats 4000000 in
theorem nt_b237 (P : RP) (V : BV) (c lo hi : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc : c ≤ P.n) (hlo : lo ≤ P.n) (hhi : hi ≤ P.n)
    (h08 : BitVec.ofInt 64 (V.fr .s08) = P.pB)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hk1 : lo ≤ c → ∀ s1 : MachineData, B237a P c s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 272⟩)
    (hk2 : c < lo → ∀ s1 : MachineData, B242 P V c lo hi (refineProg.toExecutable.addrOf 264) s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 264 + -26726⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 237⟩ := by
  have hk1' := Wrap.mk hk1
  have hk2' := Wrap.mk hk2
  clear hk1 hk2
  obtain ⟨F08, hF08⟩ := fr_load hm .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF08 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h08]
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, hrbx, nt_sext c (by omega)]
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, nt_idx4]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i vc sc
  have hvc : vc = BitVec.ofNat 32 lo - BitVec.ofNat 32 c := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, hrbx, hr12]
  clear_value vc sc
  subst hvc
  simp only [nt_u32, hrbx, hr12]
  rw [cond_le32]
  simp only [toInt_ofNat32 (show c < 2 ^ 31 by omega), toInt_ofNat32 (show lo < 2 ^ 31 by omega)]
  by_cases hlc : (lo : Int) ≤ c
  · simp only [hlc, decide_true, ↓reduceIte, Kraken.Effects.All]
    exact hk1'.out (by omega) _ ⟨rfl, rfl, rfl, by regk, rfl⟩
  simp only [hlc, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  refine nt_b242 P V c lo hi _ Q hm habs hrsp hnlt (by omega) hlo hhi h08 hrbx hr12 hrcx rfl
    fun s1 h => hk2'.out (by omega) s1 ⟨h.rbp, h.rsp, h.df, h.rom, h.abs, h.mem, h.rdi, h.rsi, h.rdx,
      RegK.trans (RegK.mono (show RegK [.rax, .rdi, .rbp] s _ by regk)
        (by intro r hr; simp at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)) h.regs⟩


end

end Track4.Fn.RefineP
