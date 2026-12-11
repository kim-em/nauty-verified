import NontrivialCount
import SplitMemory
import HexGraphIso.Nauty.Search.Refine

namespace NautyVerified.Standalone.RefineEnd
open Hex.GraphIso.Nauty Std Kraken.X64.Parser
set_option maxRecDepth 6000
local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout
local macro "scan_access" : tactic => `(tactic|
  simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
    BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_uInt64ToNat, BitVec.ofInt_ofNat, Nat.shiftRight_zero,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
    Width.bits, Width.bytes, MachineData.load, MachineData.store,
    Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access])

private theorem signedNat (v : Nat) (h : v < 2^31) : (BitVec.ofNat 32 v).toInt = (v : Int) := by
  rw [← BitVec.ofInt_natCast]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

private theorem split_test (s : MachineData) (i value level : Nat)
    (index : s.regs.r9.toBitVec = BitVec.ofNat 64 i)
    (arg : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 level)
    (read : Mem.loadInt s.dmem (labelSlot s.regs.r12.toBitVec i) 4 = some (value : Int))
    (vb : value < 2^31) (lb : level < 2^31) :
    NontrivialAt 84 s fun t => t.pc = nontrivialExe.addrOf (if level < value then 86 else 88) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold labelSlot at read
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    scan_access
    rw [index, read]
    simp only [Kraken.Effects.All]
    apply nontrivialBranch (k := 85) (cc := .le) (label := "L102") _ rfl (dest := 88) rfl
    apply Eventually.done
    refine ⟨?_, rfl, rfl⟩
    have diff : ((value : Int) - level).bmod 4294967296 = value - (level : Int) :=
      Int.bmod_eq_of_le (by omega) (by omega)
    have d : (BitVec.ofNat 32 value - BitVec.ofNat 32 level).toInt = value - (level : Int) := by
      rw [BitVec.toInt_sub, signedNat _ vb, signedNat _ lb]
      exact diff
    have sign : (BitVec.ofNat 32 value - BitVec.ofNat 32 level).msb = decide (value < level) := by
      rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, d]
      have iff : (value : Int) - level < 0 ↔ value < level := by omega
      simp only [iff]
    have zero : BitVec.ofNat 32 value - BitVec.ofNat 32 level = 0#32 ↔ value = level := by
      rw [← BitVec.toInt_inj, d, BitVec.toInt_zero]
      omega
    simp (config := {zetaDelta := true}) [CondCode.interp, arg, sign, zero, signedNat _ vb,
      signedNat _ lb, diff]
    by_cases h : level < value
    · simp [h, show ¬value < level by omega, show value ≠ level by omega]
    · have hl : value < level ∨ value = level := by omega
      rcases hl with hl | hl <;> simp [hl, h] <;> rfl


private theorem split_back (s : MachineData) {P : MachineState → Prop}
    (go : NontrivialAt 83 s P) : NontrivialAt 87 s P := by
  apply step_at (p := splitProgram ++ refineProgram) (k := 87) (d := ⸨dir| jmp Lf7 ⸩) rfl
  letI := nontrivialExe.labels
  have target : Kraken.label! "Lf7" = nontrivialExe.addrOf 83 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (p := splitProgram ++ refineProgram) (k := 83) (lbl := "Lf7") rfl)
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm, Int64.sub_add_cancel, target]
  exact go


private theorem split_next (s : MachineData) (i : Nat) (ix : s.regs.r9 = UInt64.ofNat i)
    (fit : i+1 < 2^32) :
    NontrivialAt 86 s fun t => t.pc = nontrivialExe.addrOf 83 ∧
      t.data.regs = {s.regs with r9 := .ofNat (i+1)} ∧ t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    apply split_back
    apply Eventually.done
    refine ⟨rfl,?_,rfl⟩
    simp (config := {zetaDelta := true}) [ix, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^32 by omega)]
    rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) fit]
    exact (UInt64.ofNat_add i 1)

/-- Traverse the entire splitter cell until its first closed boundary. -/
theorem linked_splitter_end (s : MachineData) (ptn : Array Nat) (level i : Nat)
    (size : ptn.size < 2^31) (lev : level < 2^31)
    (valid : ∀ j < ptn.size, ptn[j]! < 2^31)
    (closes : ∃ j, i ≤ j ∧ j < ptn.size ∧ ptn[j]! ≤ level)
    (ix : s.regs.r9 = UInt64.ofNat i)
    (arg : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 level)
    (image : LabelsAt s.dmem s.regs.r12.toBitVec ptn) :
    NontrivialAt 83 s fun t => t.pc = nontrivialExe.addrOf 88 ∧
      t.data.regs = {s.regs with r9 := .ofNat (cellEnd ptn level i)} ∧ t.data.dmem = s.dmem := by
  obtain ⟨j,ij,bound,close⟩ := closes
  induction distance : j-i generalizing i s with
  | zero =>
    have eq : i = j := by omega
    subst i
    apply step_at (p := splitProgram ++ refineProgram) (k := 83) (d := .label "Lf7") rfl
    apply eventually_weaken _ _ _ _ _ (split_test s j ptn[j]! level (by rw [ix]; rfl) arg
      (image j bound) (valid j bound) lev)
    rintro t ⟨pc,regs,mem⟩
    have nlen : ptn.size - j = (ptn.size - (j+1))+1 := by omega
    have done : cellEnd ptn level j = j := by
      unfold cellEnd
      rw [nlen,cellEnd.go,ite_eq_right (by omega)]
    exact ⟨by simpa [show ¬level < ptn[j]! by omega] using pc, by rw [done,← ix,regs],mem⟩
  | succ k ih =>
    have boundI : i < ptn.size := by omega
    have nlen : ptn.size - i = (ptn.size - (i+1))+1 := by omega
    apply step_at (p := splitProgram ++ refineProgram) (k := 83) (d := .label "Lf7") rfl
    apply eventually_trans _ _ _ _ (split_test s i ptn[i]! level (by rw [ix];rfl) arg
      (image i boundI) (valid i boundI) lev)
    rintro ⟨a,pc⟩ ⟨loc,regs,mem⟩
    dsimp only at loc regs mem
    by_cases cont : level < ptn[i]!
    · simp only [cont,ite_true] at loc
      subst pc
      apply eventually_trans _ _ _ _ (split_next a i (by rw [regs,ix]) (by omega))
      rintro ⟨b,pc⟩ ⟨loc,regsB,memB⟩
      dsimp only at loc regsB memB
      subst pc
      have recur := ih b (i+1) (by rw [regsB]) (by simpa only [regsB,regs] using arg)
        (by simpa only [regsB,regs,memB,mem] using image) (by omega) (by omega)
      apply eventually_weaken _ _ _ _ _ recur
      rintro t ⟨pc,regsT,memT⟩
      have same : cellEnd ptn level i = cellEnd ptn level (i+1) := by
        unfold cellEnd
        rw [nlen,cellEnd.go,ite_eq_left cont]
      exact ⟨pc,by rw [same,regsT,regsB,regs],memT.trans (memB.trans mem)⟩
    · simp only [cont,ite_false] at loc
      apply Eventually.done
      have done : cellEnd ptn level i = i := by
        unfold cellEnd
        rw [nlen,cellEnd.go,ite_eq_right cont]
      exact ⟨loc,by rw [done,← ix,regs],mem⟩

private theorem cell_test (s : MachineData) (i value level : Nat)
    (index : s.regs.rcx.toBitVec = BitVec.ofNat 64 i)
    (arg : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 level)
    (read : Mem.loadInt s.dmem (labelSlot s.regs.r12.toBitVec i) 4 = some (value : Int))
    (vb : value < 2^31) (lb : level < 2^31) :
    NontrivialAt 137 s fun t => t.pc = nontrivialExe.addrOf (if level < value then 139 else 141) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold labelSlot at read
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    scan_access
    rw [index, read]
    simp only [Kraken.Effects.All]
    apply nontrivialBranch (k := 138) (cc := .le) (label := "L1ab") _ rfl (dest := 141) rfl
    apply Eventually.done
    refine ⟨?_, rfl, rfl⟩
    have diff : ((value : Int) - level).bmod 4294967296 = value - (level : Int) :=
      Int.bmod_eq_of_le (by omega) (by omega)
    have d : (BitVec.ofNat 32 value - BitVec.ofNat 32 level).toInt = value - (level : Int) := by
      rw [BitVec.toInt_sub, signedNat _ vb, signedNat _ lb]
      exact diff
    have sign : (BitVec.ofNat 32 value - BitVec.ofNat 32 level).msb = decide (value < level) := by
      rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, d]
      have iff : (value : Int) - level < 0 ↔ value < level := by omega
      simp only [iff]
    have zero : BitVec.ofNat 32 value - BitVec.ofNat 32 level = 0#32 ↔ value = level := by
      rw [← BitVec.toInt_inj, d, BitVec.toInt_zero]
      omega
    simp (config := {zetaDelta := true}) [CondCode.interp, arg, sign, zero, signedNat _ vb,
      signedNat _ lb, diff]
    by_cases h : level < value
    · simp [h, show ¬value < level by omega, show value ≠ level by omega]
    · have hl : value < level ∨ value = level := by omega
      rcases hl with hl | hl <;> simp [hl, h] <;> rfl


private theorem cell_back (s : MachineData) {P : MachineState → Prop}
    (go : NontrivialAt 136 s P) : NontrivialAt 140 s P := by
  apply step_at (p := splitProgram ++ refineProgram) (k := 140) (d := ⸨dir| jmp L1a1 ⸩) rfl
  letI := nontrivialExe.labels
  have target : Kraken.label! "L1a1" = nontrivialExe.addrOf 136 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (p := splitProgram ++ refineProgram) (k := 136) (lbl := "L1a1") rfl)
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm, Int64.sub_add_cancel, target]
  exact go


private theorem cell_next (s : MachineData) (i : Nat) (ix : s.regs.rcx = UInt64.ofNat i)
    (fit : i+1 < 2^32) :
    NontrivialAt 139 s fun t => t.pc = nontrivialExe.addrOf 136 ∧
      t.data.regs = {s.regs with rcx := .ofNat (i+1)} ∧ t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    apply cell_back
    apply Eventually.done
    refine ⟨rfl,?_,rfl⟩
    simp (config := {zetaDelta := true}) [ix, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^32 by omega)]
    rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) fit]
    exact (UInt64.ofNat_add i 1)

/-- Traverse the entire current cell until its first closed boundary. -/
theorem linked_cell_end (s : MachineData) (ptn : Array Nat) (level i : Nat)
    (size : ptn.size < 2^31) (lev : level < 2^31)
    (valid : ∀ j < ptn.size, ptn[j]! < 2^31)
    (closes : ∃ j, i ≤ j ∧ j < ptn.size ∧ ptn[j]! ≤ level)
    (ix : s.regs.rcx = UInt64.ofNat i)
    (arg : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 level)
    (image : LabelsAt s.dmem s.regs.r12.toBitVec ptn) :
    NontrivialAt 136 s fun t => t.pc = nontrivialExe.addrOf 141 ∧
      t.data.regs = {s.regs with rcx := .ofNat (cellEnd ptn level i)} ∧ t.data.dmem = s.dmem := by
  obtain ⟨j,ij,bound,close⟩ := closes
  induction distance : j-i generalizing i s with
  | zero =>
    have eq : i = j := by omega
    subst i
    apply step_at (p := splitProgram ++ refineProgram) (k := 136) (d := .label "L1a1") rfl
    apply eventually_weaken _ _ _ _ _ (cell_test s j ptn[j]! level (by rw [ix]; rfl) arg
      (image j bound) (valid j bound) lev)
    rintro t ⟨pc,regs,mem⟩
    have nlen : ptn.size - j = (ptn.size - (j+1))+1 := by omega
    have done : cellEnd ptn level j = j := by
      unfold cellEnd
      rw [nlen,cellEnd.go,ite_eq_right (by omega)]
    exact ⟨by simpa [show ¬level < ptn[j]! by omega] using pc, by rw [done,← ix,regs],mem⟩
  | succ k ih =>
    have boundI : i < ptn.size := by omega
    have nlen : ptn.size - i = (ptn.size - (i+1))+1 := by omega
    apply step_at (p := splitProgram ++ refineProgram) (k := 136) (d := .label "L1a1") rfl
    apply eventually_trans _ _ _ _ (cell_test s i ptn[i]! level (by rw [ix];rfl) arg
      (image i boundI) (valid i boundI) lev)
    rintro ⟨a,pc⟩ ⟨loc,regs,mem⟩
    dsimp only at loc regs mem
    by_cases cont : level < ptn[i]!
    · simp only [cont,ite_true] at loc
      subst pc
      apply eventually_trans _ _ _ _ (cell_next a i (by rw [regs,ix]) (by omega))
      rintro ⟨b,pc⟩ ⟨loc,regsB,memB⟩
      dsimp only at loc regsB memB
      subst pc
      have recur := ih b (i+1) (by rw [regsB]) (by simpa only [regsB,regs] using arg)
        (by simpa only [regsB,regs,memB,mem] using image) (by omega) (by omega)
      apply eventually_weaken _ _ _ _ _ recur
      rintro t ⟨pc,regsT,memT⟩
      have same : cellEnd ptn level i = cellEnd ptn level (i+1) := by
        unfold cellEnd
        rw [nlen,cellEnd.go,ite_eq_left cont]
      exact ⟨pc,by rw [same,regsT,regsB,regs],memT.trans (memB.trans mem)⟩
    · simp only [cont,ite_false] at loc
      apply Eventually.done
      have done : cellEnd ptn level i = i := by
        unfold cellEnd
        rw [nlen,cellEnd.go,ite_eq_right cont]
      exact ⟨loc,by rw [done,← ix,regs],mem⟩

end NautyVerified.Standalone.RefineEnd
