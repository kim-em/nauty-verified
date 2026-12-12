import Track4.Fn.Refine.NontrivWiden

/-!
# The nontrivial pass: widening the count window (after the first `memset`, the second)
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

theorem nt_negadd32 {k c m : Nat} (hm : m = k + c) (hk : k + c < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (-BitVec.ofNat 32 k) + BitVec.ofNat 64 m) =
      BitVec.ofNat 32 c := by
  subst hm
  rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
    nt_sw32, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]

/-- After the first `memset`, at `L4081af`: `bmin = c` (`r12d`), `bmax` reloaded (`ecx`). -/
structure B264 (P : RP) (c hi : Nat) (s s1 : MachineData) : Prop where
  dmem : s1.dmem = s.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rcx, .r9, .r11, .r12] s s1
  r12 : s1.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 c
  rcx : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L408166` (back from the first `memset`) to `L4081af`: `bmin = c`; `c ≤ bmax`, so the `jle`
at `L408186` is taken. -/
theorem nt_b264 (P : RP) (V : BV) (c lo hi : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hcl : c < lo) (hlh : lo ≤ hi) (hhi : hi ≤ P.n)
    (h1c : BitVec.ofInt 32 (V.fr .s1c) = BitVec.ofNat 32 (lo - 1 - c))
    (h24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 hi)
    (h20 : BitVec.ofInt 32 (V.fr .s20) = BitVec.ofNat 32 (lo - 1))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hk : ∀ s1 : MachineData, B264 P c hi s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 286⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 264⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F1c, hF1c⟩ := fr_load hm .s1c
  obtain ⟨F24, hF24⟩ := fr_load hm .s24
  obtain ⟨F20, hF20⟩ := fr_load hm .s20
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1c ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF24 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF20 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h1c, h24, h20]
  rename_i vx afx
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx
  subst hvx
  sym =>
  kstep 1
  tactic =>
  rename_i vn sn
  have hvn : vn = -BitVec.ofNat 32 (lo - 1 - c) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]
  clear_value vn sn
  subst hvn
  sym =>
  kstep 1
  tactic =>
  rename_i v2 s2
  have hv2 : v2 = BitVec.ofNat 32 c - BitVec.ofNat 32 lo := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, hrbx, hr12]
  clear_value v2
  subst hv2
  have hcond : ((BitVec.ofNat 32 c - BitVec.ofNat 32 lo).msb == ((BitVec.ofNat 32 c - BitVec.ofNat 32 lo).toInt !=
      (BitVec.ofNat 32 c).toInt - (BitVec.ofNat 32 lo).toInt)) = false := by
    rw [cond_ge32, toInt_ofNat32 (show c < 2 ^ 31 by omega), toInt_ofNat32 (show lo < 2 ^ 31 by omega)]
    simp only [decide_eq_false_iff_not]; omega
  sym =>
  kstep 1
  tactic =>
  rename_i vm
  have hvm : vm = -BitVec.ofNat 32 (lo - 1 - c) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hr12, hcond, Bool.false_eq_true, ↓reduceIte,
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]
  clear_value vm
  subst hvm
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, nt_sw64 (show lo - 1 < 2 ^ 32 by omega)]
  rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
    nt_negadd32 (k := lo - 1 - c) (c := c) (show lo - 1 = lo - 1 - c + c by omega) (by omega)]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, nt_u32, hrbx,
    BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]
  rw [cond_le32, toInt_ofNat32 (show c < 2 ^ 31 by omega), toInt_ofNat32 (show hi < 2 ^ 31 by omega)]
  simp only [show (c : Int) ≤ hi by omega, decide_true, ↓reduceIte, Kraken.Effects.All]
  exact hk'.out _ ⟨rfl, rfl, rfl, by regk, by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq],
    by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]⟩

/-- At `memset`'s entry from the `call` at `L4081a8` (return address `ra`): the window
`bucket[bmax + 1, c + 1)` split out, its address, `0` and its length in bytes. -/
structure B272 (P : RP) (V : BV) (c hi : Nat) (ra : Int64) (s s1 : MachineData) : Prop where
  rsp : s1.regs.rsp.toBitVec = P.r - 256#64
  df : s1.df = s.df
  rom : s1.rom = s.rom
  abs : Absent bitTbl 512 s1.dmem
  mem : s1.dmem =⋆ RetCell ra s1.regs.rsp.toBitVec ⋆ (Reserve 0 s1.regs.rsp.toBitVec ⋆
    (CellsAt 4 (cellAddr 4 P.pB (hi + 1)) (fun x => V.bk (hi + 1 + x)) (c - hi) ⋆ ntWin P V (hi + 1) (c - hi)))
  rdi : s1.regs.rdi.toBitVec = cellAddr 4 P.pB (hi + 1)
  rsi : s1.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s1.regs.rdx.toBitVec.toNat = 4 * (c - hi)
  regs : RegK [.rax, .rcx, .rdx, .rsi, .rdi, .rsp] s s1

set_option maxHeartbeats 4000000 in
/-- `L408184`: if `c ≤ bmax` on to `L4081af`; otherwise to the second `call memset`. -/
theorem nt_b272 (P : RP) (V : BV) (c hi : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc : c ≤ P.n) (hhi : hi ≤ P.n)
    (h08 : BitVec.ofInt 64 (V.fr .s08) = P.pB)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hk1 : c ≤ hi → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 286⟩)
    (hk2 : hi < c → ∀ s1 : MachineData, B272 P V c hi (refineProg.toExecutable.addrOf 285) s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 285 + -26797⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 272⟩ := by
  have hk1' := Wrap.mk hk1
  have hk2' := Wrap.mk hk2
  clear hk1 hk2
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, nt_u32, hrbx, hrcx,
    BitVec.setWidth_eq]
  rw [cond_le32, toInt_ofNat32 (show c < 2 ^ 31 by omega), toInt_ofNat32 (show hi < 2 ^ 31 by omega)]
  by_cases hch : (c : Int) ≤ hi
  · simp only [hch, decide_true, ↓reduceIte, Kraken.Effects.All]
    exact hk1'.out (by omega) _ rfl rfl rfl (by regk)
  simp only [hch, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  have hhc : hi < c := by omega
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, hrbx, nt_sw64 (show c < 2 ^ 32 by omega)]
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
  rename_i v1 s1
  have hv1 : v1 = BitVec.ofNat 32 (c - hi) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_sw32, hrcx]
    exact nt_sub32 (by omega) (by omega)
  clear_value v1 s1
  subst hv1
  sym =>
  kstep 1
  tactic =>
  rename_i v2 s2
  have hv2 : v2 = BitVec.ofNat 32 (hi + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrcx]
    rw [BitVec.add_comm, ← BitVec.ofNat_add]
  clear_value v2 s2
  subst hv2
  sym =>
  kstep 1
  tactic =>
  rename_i v3 s3
  have hv3 : v3 = BitVec.ofNat 32 (c - hi - 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]
    exact nt_sub32 (by omega) (by omega)
  clear_value v3 s3
  subst hv3
  simp only [nt_sw64 (show c - hi - 1 < 2 ^ 32 by omega)]
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, nt_sw64 (show hi + 1 < 2 ^ 32 by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq,
    nt_sw32, nt_sext (hi + 1) (by omega)]
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero]
  rw [nt_lea44 _ (by omega)]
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
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, nt_idx4]
  obtain ⟨bs, hbl, hbs⟩ := Owned.elim (show s.dmem =⋆ Owned 8 (P.r - 256#64) ⋆ _ by
    rw [nt_body_win P _ (show hi + 1 + (c - hi) ≤ P.n + 2 by omega)] at hm; exact hm)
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
  have hm4 := nt_push hm habs (show hi + 1 + (c - hi) ≤ P.n + 2 by omega) (P.r - 256#64) rfl
    (refineProg.toExecutable.addrOf 285) _ rfl
  exact hk2'.out hhc _ ⟨rfl, rfl, rfl, hm4.2, hm4.1, rfl, rfl, by simp; omega, by regk⟩

/-- `L4081ad` (back from the second `memset`): `bmax = c` (`ecx = ebx`). -/
theorem nt_b285 (P : RP) (c : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hk : ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rcx] s s1 →
      s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 286⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 285⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  refine hk'.out _ rfl rfl rfl (by regk) ?_
  simp only [nt_u32, hrbx, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]

end

end Track4.Fn.RefineP
