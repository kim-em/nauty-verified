import AutomLoop

namespace NautyVerified.Standalone
open Autom
variable [Kraken.WellFormedLayout automProgram]

theorem autom_word_load (s : MachineData) (x : Word)
    (read : Mem.loadInt s.dmem (s.regs.r9.toBitVec + s.regs.r11.toBitVec * 8#64) 8 = some (x.toNat : Int)) :
    AutomAt 27 s fun t => t.pc = automExe.addrOf 28 ∧
      t.data.regs = {s.regs with rax := .ofBitVec x} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    autom_access
    rw [read]
    simp [Kraken.Effects.All]
    exact Eventually.done _ ⟨rfl,rfl,rfl⟩

theorem autom_chunk_ptr (s : MachineData) :
    AutomAt 29 s fun t => t.pc = automExe.addrOf 32 ∧
      t.data.regs = {s.regs with r8 := .ofBitVec (s.regs.rsi.toBitVec + (s.regs.r11.toBitVec <<< (8 : Nat)))} ∧
      t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 2; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    repeat' apply And.intro
    all_goals sym => kstep 1; tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl

theorem autom_next_word (s : MachineData) (w m : Nat)
    (hw : s.regs.r11 = .ofNat w) (hm : s.regs.r12 = .ofNat m)
    (wb : w+1 < 2^64) (mb : m < 2^64) :
    AutomAt 52 s fun t => t.pc = automExe.addrOf (if w+1 < m then 26 else 55) ∧
      t.data.regs = {s.regs with r11 := .ofNat (w+1)} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 2; tactic =>
    apply automBranch (cc := .b) (label := "A4e") _ rfl (dest := 26) rfl
    apply Eventually.done
    refine ⟨?_,?_,rfl⟩
    · have inc : BitVec.ofNat 64 w + 1#64 = BitVec.ofNat 64 (w+1) := (BitVec.ofNat_add ..).symm
      have borrow : ((BitVec.ofNat 64 (w+1) - BitVec.ofNat 64 m).unsigned =
          (BitVec.ofNat 64 (w+1)).unsigned - (BitVec.ofNat 64 m).unsigned) ↔ m ≤ w+1 := by
        simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wb,
          Nat.mod_eq_of_lt mb]
        omega
      simp (config := {zetaDelta := true}) only [CondCode.interp,Nat.shiftRight_zero, BitVec.ofNat_toNat,
        hw,hm,UInt64.toBitVec_ofNat,BitVec.setWidth_eq,
        show (UInt64.ofNat w).toBitVec = BitVec.ofNat 64 w from rfl,
        show (UInt64.ofNat m).toBitVec = BitVec.ofNat 64 m from rfl,inc,borrow]
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', beq_iff_eq]
      change automExe.addrOf (if ¬(BitVec.ofNat 64 w + 1#64 - BitVec.ofNat 64 m).unsigned =
        (BitVec.ofNat 64 w + 1#64).unsigned - (BitVec.ofNat 64 m).unsigned then 26 else 55) = _
      simp only [inc,borrow,Nat.not_le]
    · simp (config := {zetaDelta := true}) [hw, Nat.mod_eq_of_lt (show w < 18446744073709551616 by omega)]
      rfl

theorem autom_advance_row (s : MachineData) (i : Nat)
    (hi : s.regs.rbx = .ofNat i) (fit : i+1 < 2^32) :
    AutomAt 55 s fun t => t.pc = automExe.addrOf 10 ∧
      t.data.regs = {s.regs with
        r9 := .ofBitVec (s.regs.r9.toBitVec + s.regs.r12.toBitVec * 8#64)
        rbx := .ofNat (i+1)} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    autom_access
    sym => kstep 2; tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      simp (config := {zetaDelta := true}) [hi]
      apply UInt64.toBitVec_inj.mp
      change (BitVec.ofNat 32 (i%2^64) + BitVec.ofNat 32 1).setWidth 64 = BitVec.ofNat 64 i + BitVec.ofNat 64 1
      rw [Nat.mod_eq_of_lt (show i < 2^64 by omega), ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        BitVec.setWidth_ofNat_of_le_of_lt (by decide) fit]

end NautyVerified.Standalone
