import Track4.Fn.Refine.NontrivMLoop
import Track4.Fn.Refine.Trivial

/-!
# The nontrivial pass: after the member loop

`L4081cb`: `bmin == bmax` (all counts equal) goes to `L40847f` (`longcode = MASH(longcode,
bmin + cell1)`, `cell1 = cell2`), then the cell step `L408420` (`++cell1 < n`); otherwise the
scan `L408220` (`jg` at `L4081f1` dead: `bmin ≤ bmax`).
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

theorem nt_sub_zero32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == BitVec.zero 32) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0#32 := by
      intro e
      apply h
      bv_omega
    simp [BitVec.zero, this, h]

/-- What `L4081cb` leaves (both ways): `rbp = bmin`, `r14d = cell2`, `r12 = bucket`. -/
structure E295 (P : RP) (lo e : Nat) (s s1 : MachineData) : Prop where
  dmem : s1.dmem = s.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rbp, .r8, .r12, .r14] s s1
  rbp : s1.regs.rbp.toBitVec = BitVec.ofNat 64 lo
  r14 : s1.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e
  r12 : s1.regs.r12.toBitVec = P.pB

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
theorem nt_e295 (P : RP) (V : BV) (lo hi e c1 : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hlh : lo ≤ hi) (hhi : hi ≤ P.n) (he : e < P.n) (hc1 : c1 < P.n)
    (h08 : BitVec.ofInt 64 (V.fr .s08) = P.pB)
    (h74 : BitVec.ofInt 32 (V.fr .s74) = BitVec.ofNat 32 e)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hk1 : lo = hi → ∀ s1, E295 P lo e s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 476⟩)
    (hk2 : lo < hi → ∀ s1, E295 P lo e s s1 →
      s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c1 →
      s1.regs.r8.toBitVec.setWidth 32 = -1#32 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 303⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 295⟩ := by
  have hk1' := Wrap.mk hk1
  have hk2' := Wrap.mk hk2
  clear hk1 hk2
  obtain ⟨F74, hF74⟩ := fr_load hm .s74
  obtain ⟨F08, hF08⟩ := fr_load hm .s08
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, hr12, nt_sext lo (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF74 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h74]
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
  rename_i stt
  have hz : stt.zf = decide (lo = hi) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, nt_sw32, hrcx]
    exact nt_sub_zero32 (by omega) (by omega)
  have hg : (!stt.zf && stt.sf == stt.of) = false := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, nt_sw32, hrcx]
    rw [cond_g32, toInt_ofNat32 (show lo < 2 ^ 31 by omega), toInt_ofNat32 (show hi < 2 ^ 31 by omega)]
    simp only [decide_eq_false_iff_not]; omega
  clear_value stt
  sym =>
  kstep 1
  tactic =>
  by_cases hlo : lo = hi
  · subst hlo
    simp only [hz, decide_true, ↓reduceIte, Kraken.Effects.All]
    exact hk1'.out rfl _ ⟨rfl, rfl, rfl, by regk, rfl,
      by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq], rfl⟩
  · simp only [hz, hlo, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF18 ?_
      kaddr; rw [hrsp]; congr 1; try decide
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h18]
    sym =>
    kstep 2
    tactic =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact hk2'.out (by omega) _ ⟨rfl, rfl, rfl, by regk, rfl,
      by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq], rfl⟩
      (by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]) rfl

/-- The frame after `L40847f`: `cell1 = cell2`, `longcode = MASH(longcode, bmin + cell1)`. -/
def ntVe (V : BV) (e lc k : Nat) : BV :=
  { V with fr := setF (setF V.fr .s18 (BitVec.ofNat 32 e).toInt) .s50 (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc k)).toInt }

set_option maxHeartbeats 4000000 in
/-- `L40847f` (all counts `hi`): `longcode = MASH(longcode, hi + cell1)`, `cell1 = cell2`, to
`L408420`. -/
theorem nt_e476 (P : RP) (V : BV) (hi e c1 lc : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hhi : hi ≤ P.n) (hc1 : c1 < P.n)
    (h50 : BitVec.ofInt 64 (V.fr .s50) = BitVec.ofNat 64 lc) (hlc : lc < 2147483648)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e)
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P (ntVe V e lc (hi + c1))) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rax, .rcx] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 453⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 476⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F50, hF50⟩ := fr_load hm .s50
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF50 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h50]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h18]
  simp only [nt_u32, hrcx]
  rw [← BitVec.ofNat_add, Nat.add_comm c1 hi]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  simp only [nt_u32, hr14] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with fr := setF V.fr .s18 (BitVec.ofNat 32 e).toInt }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_fst hm habs .s18 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 3
  tactic =>
  rename_i vm _
  have hvm : vm = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc (hi + c1)) := by
    simp (config := { zetaDelta := true }) only []
    tsimp
    rw [nt_sw64 (show hi + c1 < 2 ^ 32 by omega)]
    exact tr_mash_bv hlc
  clear_value vm
  subst hvm
  have hmk := tr_mash_lt lc (hi + c1)
  obtain ⟨F5, h5⟩ := fr_load hm1 .s50
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h5 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  simp only [ofNat_toNat_bv, BitVec.ofNat_toNat, nt_sw64 (show Hex.GraphIso.Nauty.mash lc (hi + c1) < 2 ^ 32 by omega)] at hdm
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P (ntVe V e lc (hi + c1))) ∧ Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_fst hm1 habs1 .s50 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  exact hk'.out _ hm2 habs2 rfl rfl (by regk)

set_option maxHeartbeats 4000000 in
/-- **The cell step `L408420`**: `++cell1`; back to `L407fa0` while `cell1 < n`, else on to
`L408436`. -/
theorem nt_cstep (P : RP) (V : BV) (c : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824) (hc : c < P.n)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c)
    (hk1 : c + 1 < P.n → ∀ s1 : MachineData,
      (s1.dmem =⋆ Body P { V with fr := setF V.fr .s18 (BitVec.ofNat 32 (c + 1)).toInt }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rax] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 143⟩)
    (hk2 : P.n ≤ c + 1 → ∀ s1 : MachineData,
      (s1.dmem =⋆ Body P { V with fr := setF V.fr .s18 (BitVec.ofNat 32 (c + 1)).toInt }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rax] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 458⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 453⟩ := by
  have hk1' := Wrap.mk hk1
  have hk2' := Wrap.mk hk2
  clear hk1 hk2
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h18]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    (try kaddr); rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  rw [BitVec.add_comm 1#32, ← BitVec.ofNat_add] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with fr := setF V.fr .s18 (BitVec.ofNat 32 (c + 1)).toInt }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_fst hm habs .s18 (by (try kaddr); rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  obtain ⟨F18', hF18'⟩ := fr_load hm1 .s18
  obtain ⟨bs, Fn, hbl, hbv, hFn⟩ := tr_n_load hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18' ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, setF, ↓reduceIte, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show Int64.toInt 280 = 280 from rfl,
      show BitVec.ofInt 64 (280 : Int) = 280#64 from rfl]; bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [hbv, BitVec.ofInt_natCast]
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  have hc : (!st.zf && st.sf == st.of) = decide (((c + 1 : Nat) : Int) < P.n) := by
    rw [← hst]
    simp only [nt_u32, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]
    rw [cond_g32, toInt_ofNat32 (show P.n < 2 ^ 31 by omega), toInt_ofNat32 (show c + 1 < 2 ^ 31 by omega)]
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  by_cases hlt : ((c + 1 : Nat) : Int) < P.n
  · simp only [hlt, decide_true, ↓reduceIte, Kraken.Effects.All]
    exact hk1'.out (by omega) _ hm1 habs1 rfl rfl (by regk)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact hk2'.out (by omega) _ hm1 habs1 rfl rfl (by regk)

end

end Track4.Fn.RefineP
