import Kraken.Tactics
import SplitMemory
import RecoverProgram

namespace NautyVerified.Standalone

local instance : Kraken.WellFormedLayout recoverProgram := recoverLayout

abbrev recoverExe := recoverProgram.toExecutable
abbrev RecoverAt (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 recoverExe) P ⟨s, recoverExe.addrOf pc⟩

private theorem branch {k dest : Nat} {label : String} {cc : CondCode}
    (s : MachineData) {P : MachineState → Prop}
    (op : recoverProgram[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : recoverProgram.findIdx? (·.isLabel label) = some dest)
    (go : RecoverAt (if cc.interp s.status then dest else k+1) s P) : RecoverAt k s P := by
  unfold RecoverAt
  apply step_at op
  letI := recoverExe.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, recoverExe.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ite_true, ite_false, Kraken.Effects.All, RecoverAt] using go


local macro "recover_access" : tactic => `(tactic|
  simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
    BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_uInt64ToNat, BitVec.ofInt_ofNat, Nat.shiftRight_zero,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
    Width.bits, Width.bytes, MachineData.load, MachineData.store,
    Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access])

theorem recover_entry (s : MachineData) :
    RecoverAt 1 s fun t => t.pc = recoverExe.addrOf 3 ∧
      t.data.regs = {s.regs with rax := 0} ∧ t.data.dmem = s.dmem := by
  unfold RecoverAt
  sym => kstep 1; tactic =>
    apply Eventually.done
    simp (config := {zetaDelta := true}) <;> rfl

theorem recover_test (s : MachineData) (i n : Nat)
    (hi : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 i)
    (hn : BitVec.ofNat 32 s.regs.rdx.toNat = BitVec.ofNat 32 n)
    (ib : i < 2^32) (nb : n < 2^32) :
    RecoverAt 3 s fun t => t.pc = recoverExe.addrOf (if i < n then 5 else 12) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold RecoverAt
  sym => kstep 1; tactic =>
    apply branch (cc := .ae) (label := "R12") _ rfl (dest := 11) rfl
    apply Eventually.done
    refine ⟨?_, rfl, rfl⟩
    have borrow : (BitVec.ofNat 32 i - BitVec.ofNat 32 n).unsigned =
        (BitVec.ofNat 32 i).unsigned - (BitVec.ofNat 32 n).unsigned ↔ n ≤ i := by
      simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ib,
        Nat.mod_eq_of_lt nb]
      omega
    simp (config := {zetaDelta := true}) [CondCode.interp, hi, hn, borrow]
    by_cases h : i < n <;> simp [h, show (n ≤ i) ↔ ¬i < n by omega] <;> rfl

private theorem signedNat (v : Nat) (h : v < 2^31) : (BitVec.ofNat 32 v).toInt = (v : Int) := by
  rw [← BitVec.ofInt_natCast]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem recover_value_test (s : MachineData) (i value level : Nat)
    (index : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (arg : BitVec.ofNat 32 s.regs.rsi.toNat = BitVec.ofNat 32 level)
    (read : Mem.loadInt s.dmem (labelSlot s.regs.rdi.toBitVec i) 4 = some (value : Int))
    (vb : value < 2^31) (lb : level < 2^31) :
    RecoverAt 5 s fun t => t.pc = recoverExe.addrOf (if level < value then 7 else 9) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold labelSlot at read
  unfold RecoverAt
  sym => kstep 1; tactic =>
    recover_access
    rw [index, read]
    simp only [Kraken.Effects.All]
    apply branch (cc := .le) (label := "Re") _ rfl (dest := 8) rfl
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

theorem recover_store (s : MachineData) (i inf : Nat)
    (index : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (arg : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 inf)
    (write : ∃ old, Mem.loadInt s.dmem (labelSlot s.regs.rdi.toBitVec i) 4 = some old)
    (fit : inf < 2^31) :
    RecoverAt 7 s fun t => t.pc = recoverExe.addrOf 9 ∧ t.data.regs = s.regs ∧
      t.data.dmem = Mem.storeInt s.dmem (labelSlot s.regs.rdi.toBitVec i) 4 (inf : Int) := by
  obtain ⟨old, write⟩ := write
  unfold labelSlot at *
  unfold RecoverAt
  sym => kstep 1; tactic =>
    recover_access
    rw [index, write]
    simp only [Kraken.Effects.All]
    apply Eventually.done
    refine ⟨rfl, rfl, ?_⟩
    simp (config := {zetaDelta := true}) [arg, signedNat _ fit]

theorem recover_increment (s : MachineData) (i : Nat)
    (hi : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 i) (fit : i+1 < 2^32) :
    RecoverAt 9 s fun t => t.pc = recoverExe.addrOf 3 ∧
      t.data.regs = {s.regs with rax := .ofNat (i+1)} ∧ t.data.dmem = s.dmem := by
  unfold RecoverAt
  sym => kstep 2; tactic =>
    apply Eventually.done
    refine ⟨?_, ?_, rfl⟩
    · rfl
    · simp (config := {zetaDelta := true}) [hi]
      apply UInt64.toBitVec_inj.mp
      change (BitVec.ofNat 32 i + BitVec.ofNat 32 1).setWidth 64 = BitVec.ofNat 64 i + BitVec.ofNat 64 1
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

theorem recover_return (s : MachineData) (ra : Int64)
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    RecoverAt 12 s fun t => t.pc = ra ∧ t.data.regs = {s.regs with rsp := s.regs.rsp + 8} ∧
      t.data.dmem = s.dmem := by
  unfold RecoverAt
  sym => kstep 1; tactic =>
    recover_access
    rw [read]
    simp only [Kraken.Effects.All]
    exact Eventually.done _ ⟨by simp, rfl, rfl⟩

end NautyVerified.Standalone
