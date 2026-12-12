import Track4.Fn.Refine.NontrivScanC

/-!
# The nontrivial pass: the window scan's entry and exit

`L4081f7`: `workset` saved in slot `0x08` (`r13` is the scan's `hint`), `longcode` to `rsi`,
`hint` to `r13d`, `numcells` and `active` to `r10`/`r11`. `L40829c`: `longcode` and `hint`
back, `r13 = workset`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
theorem nt_s303 (P : RP) (V : BV) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (hnc : BitVec.ofInt 64 (V.fr .sa0) = P.pnc)
    (hk : ∀ s1 : MachineData,
      (s1.dmem =⋆ Body P { V with fr := setF V.fr .s08 s.regs.r13.toBitVec.toInt }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rsi, .r13, .r10, .r11] s s1 →
      s1.regs.rsi.toBitVec = BitVec.ofInt 64 (V.fr .s50) →
      s1.regs.r13.toBitVec.setWidth 32 = BitVec.ofInt 32 (V.fr .s70) →
      s1.regs.r10.toBitVec = P.pnc → s1.regs.r11.toBitVec = P.pact →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 309⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 303⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F08, hF08⟩ := fr_load hm .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF08 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  simp only [ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with fr := setF V.fr .s08 s.regs.r13.toBitVec.toInt }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_fst hm habs .s08 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  obtain ⟨F50, hF50⟩ := fr_load hm1 .s50
  obtain ⟨F70, hF70⟩ := fr_load hm1 .s70
  obtain ⟨Fa0, hFa0⟩ := fr_load hm1 .sa0
  obtain ⟨F2, h2⟩ := tr_pact_load hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF50 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF70 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa0 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; exact (tr_rsp256 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  exact hk'.out _ hm1 habs1 rfl rfl (by regk)
    (by simp [RF.width, setF, ofInt_ofBytes_toBytes 64 8 rfl])
    (by simp [RF.width, setF, ofInt_ofBytes_toBytes 32 4 rfl])
    (by simpa [RF.width, setF, ofInt_ofBytes_toBytes 64 8 rfl] using hnc)
    (tr_ptr _)

set_option maxHeartbeats 4000000 in
theorem nt_s348 (P : RP) (V : BV) (lc h : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 lc)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 h)
    (hk : ∀ s1 : MachineData,
      (s1.dmem =⋆ Body P { V with fr := setF (setF V.fr .s50 (BitVec.ofNat 64 lc).toInt) .s70 (BitVec.ofNat 32 h).toInt }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.r13] s s1 →
      s1.regs.r13.toBitVec = BitVec.ofInt 64 (V.fr .s08) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 351⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 348⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F50, hF50⟩ := fr_load hm .s50
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF50 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  simp only [ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsi] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with fr := setF V.fr .s50 (BitVec.ofNat 64 lc).toInt }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_fst hm habs .s50 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  obtain ⟨F70, hF70⟩ := fr_load hm1 .s70
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF70 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  simp only [nt_u32, hr13] at hdm
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P { V with fr := setF (setF V.fr .s50 (BitVec.ofNat 64 lc).toInt) .s70 (BitVec.ofNat 32 h).toInt }) ∧
      Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_fst hm1 habs1 .s70 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  obtain ⟨F08, hF08⟩ := fr_load hm2 .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF08 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  exact hk'.out _ hm2 habs2 rfl rfl (by regk)
    (by simp [RF.width, setF, ofInt_ofBytes_toBytes 64 8 rfl])

end

end Track4.Fn.RefineP
