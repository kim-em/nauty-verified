import Track4.Fn.Refine.NontrivEq

/-!
# The nontrivial pass: the window scan `L408220`, first part

For the count value `x` (`rbp`) with multiplicity `m = bucket[x]` and the running start `a`
(`eax`): `m = 0` skips to `L408294`; otherwise `bucket[x] = a`, `longcode = MASH(longcode,
x + a)` (in `rsi`), `r9d = a + m`, and if `m > maxcell` (`r8d`) `maxpos = a` (slot `0x98`) and
`maxcell = m`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

/-- The frame after the `maxpos` update. -/
def ntF98 (fr : RF → Int) (m : Nat) (mc : Int) (a : Nat) : RF → Int :=
  if mc < (m : Int) then setF fr .s98 (BitVec.ofNat 32 a).toInt else fr

/-- What `L408220` leaves at `L408252` for a nonempty group. -/
structure SA (P : RP) (V : BV) (x m a lc : Nat) (mc : Int) (s s1 : MachineData) : Prop where
  mem : s1.dmem =⋆ Body P { V with bk := upd V.bk x a, fr := ntF98 V.fr m mc a }
  abs : Absent bitTbl 512 s1.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rdx, .rdi, .rsi, .r8, .r9] s s1
  rsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc (x + a))
  rdx : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m
  r9 : s1.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (a + m)
  r8 : s1.regs.r8.toBitVec.setWidth 32 = BitVec.ofInt 32 (if mc < (m : Int) then (m : Int) else mc)

theorem nt_lea32 {x y : BitVec 64} {a b : Nat} (hx : x.setWidth 32 = BitVec.ofNat 32 a)
    (hy : y.setWidth 32 = BitVec.ofNat 32 b) :
    BitVec.setWidth 32 (x + y + BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 32 (a + b) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
    BitVec.setWidth_add _ _ (by omega), hx, hy, BitVec.ofNat_add]

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
theorem nt_sA (P : RP) (V : BV) (x m a lc : Nat) (mc : Int) (s : MachineData)
    (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hx : x ≤ P.n) (ha : a ≤ P.n) (hmn : m ≤ P.n) (hlc : lc < 2147483648)
    (hmc1 : -1 ≤ mc) (hmc2 : mc < 2147483648)
    (hbk : V.bk x = (m : Int))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 x)
    (hr12 : s.regs.r12.toBitVec = P.pB)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 a)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 lc)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofInt 32 mc)
    (hk0 : m = 0 → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rdx] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 344⟩)
    (hk1 : 0 < m → ∀ s1 : MachineData, SA P V x m a lc mc s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 323⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 309⟩ := by
  have hk0' := Wrap.mk hk0
  have hk1' := Wrap.mk hk1
  clear hk0 hk1
  obtain ⟨Fb, hFb⟩ := bk_load hm (show x < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [hr12, hrbp, idx_addrK 4 x (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hbk, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 m := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, nt_sw32, BitVec.and_self,
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]
  clear_value vt
  subst hvt
  have hz : (BitVec.ofNat 32 m == BitVec.zero 32) = decide (m = 0) := by
    by_cases h : m = 0
    · subst h; simp [BitVec.zero]
    · have : BitVec.ofNat 32 m ≠ 0#32 := by intro e; apply h; bv_omega
      simp [BitVec.zero, this, h]
  sym =>
  kstep 1
  tactic =>
  by_cases hm0 : m = 0
  · simp only [hz, hm0, decide_true, ↓reduceIte, Kraken.Effects.All]
    exact hk0'.out hm0 _ rfl rfl rfl (by regk)
  simp only [hz, hm0, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  have hbp32 : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 x := by
    rw [hrbp]; exact nt_sw32 _
  sym =>
  kstep 1
  tactic =>
  tsimp
  simp only [show ∀ y : BitVec 64, BitVec.ofInt 64 (y.toInt * ((1 : Nat) : Int)) = y from
    fun y => by simp]
  rw [BitVec.setWidth_add _ _ (by omega), hrax, hbp32, ← BitVec.ofNat_add]
  sym =>
  kstep 1
  tactic =>
  tsimp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [hr12, hrbp, idx_addrK 4 x (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  simp only [nt_u32, hrax, toInt_ofNat32 (show a < 2 ^ 31 by omega)] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with bk := upd V.bk x a }) ∧ Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_bst hm habs (show x < P.n + 2 by omega)
      (by tsimp; rw [hr12, hrbp, idx_addrK 4 x (by omega), cellAddr]) rfl _
  clear hdm
  have hdx32 : (BitVec.setWidth 64 (BitVec.ofNat 32 m)).setWidth 32 = BitVec.ofNat 32 m := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  sym =>
  kstep 1
  tactic =>
  tsimp
  simp only [show ∀ y : BitVec 64, BitVec.ofInt 64 (y.toInt * ((1 : Nat) : Int)) = y from
    fun y => by simp]
  rw [BitVec.setWidth_add _ _ (by omega), hdx32, hrax, ← BitVec.ofNat_add, Nat.add_comm m a]
  sym =>
  kstep 2
  tactic =>
  rename_i vm _
  have hvm : vm = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc (x + a)) := by
    simp (config := { zetaDelta := true }) only []
    tsimp
    rw [hrsi, nt_sw64 (show a + x < 2 ^ 32 by omega), Nat.add_comm a x]
    exact tr_mash_bv hlc
  clear_value vm
  subst hvm
  have hmk := tr_mash_lt lc (x + a)
  sym =>
  kstep 1
  tactic =>
  rename_i stt
  have hle : (((stt.sf != stt.of) || stt.zf)) = decide ((m : Int) ≤ mc) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, hdx32, hr8]
    rw [cond_le32, toInt_ofNat32 (show m < 2 ^ 31 by omega), tr_toInt_ofInt32 (by omega) hmc2]
  clear_value stt
  have hsw : ∀ k : Nat, (BitVec.setWidth 64 (BitVec.ofNat 32 k)).setWidth 32 = BitVec.ofNat 32 k :=
    fun k => by rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  by_cases hmm : (m : Int) ≤ mc
  · simp only [hmm, decide_true, ↓reduceIte, Kraken.Effects.All]
    have hf : ntF98 V.fr m mc a = V.fr := by simp only [ntF98]; rw [if_neg (by omega)]
    exact hk1'.out (by omega) _ ⟨by rw [hf]; exact hm1, habs1, rfl, rfl, by regk,
      nt_sw64 (by omega), hsw m, hsw (a + m), by rw [if_neg (by omega)]; exact hr8⟩
  simp only [hmm, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  obtain ⟨F98, hF98⟩ := fr_load hm1 .s98
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF98 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  simp only [nt_u32, hrax] at hdm
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P { V with bk := upd V.bk x a, fr := ntF98 V.fr m mc a }) ∧
      Absent bitTbl 512 dm2 := by
    rw [← hdm, ntF98, if_pos (Int.not_le.mp hmm)]
    exact nt_fst hm1 habs1 .s98 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  exact hk1'.out (by omega) _ ⟨hm2, habs2, rfl, rfl, by regk,
    nt_sw64 (by omega), hsw m, hsw (a + m), by
      rw [if_pos (Int.not_le.mp hmm)]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hsw, BitVec.ofInt_natCast, nt_u32,
        BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]⟩

end

end Track4.Fn.RefineP
