import Track4.Fn.Refine.NontrivScanB

/-!
# The nontrivial pass: the window scan, the group end and the loop step

`L40827c`: `a = c2`; if `c2 ≤ cell2`, `ptn[c2 - 1] = level`. `L408294`: `++x`, back while
`x ≤ bmax`. `L40829c`: `longcode` and `hint` back to their slots, `r13 = workset`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

theorem nt_addr_m4 (p : BitVec 64) {c : Nat} (hc : 1 ≤ c) :
    p + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (Int64.toInt (-4)) = cellAddr 4 p (c - 1) := by
  rw [show BitVec.ofInt 64 (Int64.toInt (-4)) = -4#64 from rfl, cellAddr]
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega, show 4 * (j + 1) = 4 * j + 4 by omega, BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 4 + -4#64 = 0#64 from rfl,
    BitVec.add_zero]

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
theorem nt_sC (P : RP) (V : BV) (c2 e : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc2 : 1 ≤ c2) (hc2n : c2 ≤ P.n) (hen : e < P.n)
    (h60 : BitVec.ofInt 64 (V.fr .s60) = P.pp)
    (h58 : BitVec.ofInt 32 (V.fr .s58) = BitVec.ofNat 32 P.level) (hlev : P.level < 2147483648)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 c2)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e)
    (hk0 : e < c2 → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax] s s1 → s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c2 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 344⟩)
    (hk1 : c2 ≤ e → ∀ s1 : MachineData,
      (s1.dmem =⋆ Body P { V with ptn := upd V.ptn (c2 - 1) (P.level : Int) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax, .rdi, .rbx, .rdx] s s1 → s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c2 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 344⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 336⟩ := by
  have hk0' := Wrap.mk hk0
  have hk1' := Wrap.mk hk1
  clear hk0 hk1
  have hsw : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec)).setWidth 32 =
      BitVec.ofNat 32 c2 := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, hr9]
  sym =>
  kstep 2
  tactic =>
  rename_i stt
  have hg : (!stt.zf && stt.sf == stt.of) = decide ((e : Int) < c2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, hr9, hr14]
    rw [cond_g32, toInt_ofNat32 (show c2 < 2 ^ 31 by omega), toInt_ofNat32 (show e < 2 ^ 31 by omega)]
  clear_value stt
  sym =>
  kstep 1
  tactic =>
  simp only [hg]
  by_cases hlt : (e : Int) < c2
  · simp only [hlt, decide_true, ↓reduceIte, Kraken.Effects.All]
    exact hk0'.out (by omega) _ rfl rfl rfl (by regk) hsw
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  obtain ⟨F60, hF60⟩ := fr_load hm .s60
  obtain ⟨F58, hF58⟩ := fr_load hm .s58
  obtain ⟨Fp, hFp⟩ := ptn_load hm (show c2 - 1 < P.n by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF60 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h60]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF58 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h58]
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, hr9, signExtend_ofNat32' (show c2 < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    tsimp
    rw [idx_addrK 4 c2 (by omega), nt_addr_m4 _ hc2]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [toInt_ofNat32 hlev, idx_addrK 4 c2 (by omega),
    show BitVec.ofInt 64 (-4 : Int64).toInt = BitVec.ofInt 64 (Int64.toInt (-4)) from rfl,
    nt_addr_m4 _ hc2]
  have hm1 := ptn_store hm (show c2 - 1 < P.n by omega) (P.level : Int)
  have hab1 := habs.store hFp (Int.toBytes_length _ _) (P.level : Int)
  generalize Mem.storeInt s.dmem (cellAddr 4 P.pp (c2 - 1)) 4 (P.level : Int) = dm1 at hm1 hab1 ⊢
  exact hk1'.out (Int.ofNat_le.mp (Int.not_lt.mp hlt)) _ hm1 hab1 rfl rfl (by regk)
    (by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq])

set_option maxHeartbeats 4000000 in
/-- `L408294`: `++x`; back to `L408220` while `x ≤ bmax`. -/
theorem nt_sD (P : RP) (x hi : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hnlt : P.n < 1073741824) (hx : x ≤ P.n) (hhi : hi ≤ P.n)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 x)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hk : ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rbp] s s1 → s1.regs.rbp.toBitVec = BitVec.ofNat 64 (x + 1) →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if x + 1 ≤ hi then 309 else 348)⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 344⟩ := by
  generalize hA : refineProg.toExecutable.addrOf (if x + 1 ≤ hi then 309 else 348) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  rename_i vb sb
  have hvb : vb = BitVec.ofNat 64 (x + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbp]
    rw [BitVec.add_comm, BitVec.ofNat_add]
  clear_value vb sb
  subst hvb
  sym =>
  kstep 1
  tactic =>
  rename_i stt
  have hge : (stt.sf == stt.of) = decide (((x + 1 : Nat) : Int) ≤ hi) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, nt_u32, hrcx, nt_sw32]
    rw [cond_ge32, toInt_ofNat32 (show hi < 2 ^ 31 by omega), toInt_ofNat32 (show x + 1 < 2 ^ 31 by omega)]
  clear_value stt
  sym =>
  kstep 1
  tactic =>
  simp only [hge]
  by_cases h : x + 1 ≤ hi
  · simp only [show ((x + 1 : Nat) : Int) ≤ hi by omega, decide_true, ↓reduceIte, Kraken.Effects.All]
    simp only [h, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ rfl rfl rfl (by regk) rfl
  · simp only [show ¬ ((x + 1 : Nat) : Int) ≤ hi by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All]
    simp only [h, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ rfl rfl rfl (by regk) rfl

end

end Track4.Fn.RefineP
