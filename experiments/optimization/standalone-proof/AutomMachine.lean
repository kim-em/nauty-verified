import Kraken.Tactics
import AutomProgram
import AutomWord

namespace NautyVerified.Standalone

variable [Kraken.WellFormedLayout automProgram]

abbrev automExe := automProgram.toExecutable
abbrev AutomAt (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 automExe) P ⟨s, automExe.addrOf pc⟩

theorem automBranch {k dest : Nat} {label : String} {cc : CondCode}
    (s : MachineData) {P : MachineState → Prop}
    (op : automProgram[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : automProgram.findIdx? (·.isLabel label) = some dest)
    (go : AutomAt (if cc.interp s.status then dest else k+1) s P) : AutomAt k s P := by
  unfold AutomAt
  apply step_at op
  letI := automExe.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, automExe.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ite_true, ite_false, Kraken.Effects.All, AutomAt] using go


macro "autom_access" : tactic => `(tactic|
  simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
    BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_uInt64ToNat, BitVec.ofInt_ofNat, Nat.shiftRight_zero,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
    show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
    show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl,
    Width.bits, Width.bytes, MachineData.load, MachineData.store,
    Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access])


open Autom

theorem autom_bit_guard (s : MachineData) :
    AutomAt 33 s fun t => t.pc = automExe.addrOf (if s.regs.rax.toBitVec = 0 then 51 else 35) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    apply automBranch (cc := .e) (label := "A92") _ rfl (dest := 51) rfl
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp]

theorem autom_clear (s : MachineData) :
    AutomAt 48 s fun t => t.pc = automExe.addrOf 32 ∧
      t.data.regs = {s.regs with
        rdx := s.regs.rax - 1,
        rax := .ofBitVec (clear s.regs.rax.toBitVec)} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    simp only [address_size, BitVec.ofInt_toInt, BitVec.setWidth_eq,
      BitVec.ofNat_uInt64ToNat, BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 ((-1 : Int64).toInt) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
    sym => kstep 2; tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      simp (config := {zetaDelta := true}) only [clear, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl

theorem autom_isolate (s : MachineData) :
    AutomAt 35 s fun t => t.pc = automExe.addrOf 38 ∧
      t.data.regs = {s.regs with rdx := .ofBitVec (isolated s.regs.rax.toBitVec)} ∧
      t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 3; tactic =>
    apply Eventually.done
    refine ⟨rfl,?_,rfl⟩
    simp (config := {zetaDelta := true}) only [isolated, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem autom_bsr (s : MachineData) (x : Word) (nz : x ≠ 0)
    (hx : s.regs.rdx.toBitVec = isolated x) :
    AutomAt 38 s fun t => t.pc = automExe.addrOf 40 ∧
      t.data.regs = {s.regs with rdx := .ofNat (63-selected x)} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    have nonzero : isolated x ≠ 0#64 := isolated_nonzero nz
    simp (config := {zetaDelta := true}) [hx, Kraken.Effects.All]
    simp only [nonzero, ite_false]
    sym => kstep 1; tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      simp (config := {zetaDelta := true})
      have bound : (isolated x).clz.toNat < 64 :=
        (BitVec.clz_lt_iff_ne_zero.mpr nonzero : (isolated x).clz < 64#64)
      let k := (isolated x).clz.toNat
      have red : (18446744073709551616-k+63)%18446744073709551616 = 63-k := by dsimp [k]; omega
      change (UInt64.ofBitVec ((BitVec.ofNat 32 ((18446744073709551616-k+63)%18446744073709551616)).setWidth 64) ^^^ 63) = UInt64.ofNat (63-(63-k))
      rw [red]
      exact (show ∀ j : Fin 64, UInt64.ofBitVec ((BitVec.ofNat 32 (63-j.val)).setWidth 64) ^^^ 63 =
        UInt64.ofNat (63-(63-j.val)) by decide +kernel) ⟨k,bound⟩

theorem autom_perm_load (s : MachineData) (v : BitVec 32)
    (read : Mem.loadInt s.dmem (s.regs.r8.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 = some (v.toNat : Int)) :
    AutomAt 40 s fun t => t.pc = automExe.addrOf 44 ∧
      t.data.regs = {s.regs with
        rcx := .ofBitVec ((v ^^^ 63).setWidth 64)
        rdx := .ofBitVec ((v >>> (6 : Nat)).setWidth 64)} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    autom_access
    rw [read]
    simp only [Kraken.Effects.All]
    sym => kstep 2; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      repeat' apply And.intro
      all_goals sym => kstep 1; tactic =>
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) only [Width.bits, Nat.shiftRight_zero,
          BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
        have v32 := v.isLt
        simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
          Nat.mod_eq_of_lt (show v.toNat < 4294967296 from v32),
          Nat.mod_eq_of_lt (show v.toNat < 18446744073709551616 by omega), BitVec.ofNat_toNat]
        rfl

def count6 (c : UInt64) := c.toNat % 256 &&& 63

theorem autom_target_shift (s : MachineData) (word : Word)
    (read : Mem.loadInt s.dmem (s.regs.r10.toBitVec + s.regs.rdx.toBitVec * 8#64) 8 = some (word.toNat : Int)) :
    AutomAt 44 s fun t => t.pc = automExe.addrOf 46 ∧
      t.data.regs = {s.regs with rdx := .ofBitVec (word >>> count6 s.regs.rcx)} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    autom_access
    rw [read]
    simp only [Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      have lt : count6 s.regs.rcx < 64 := Nat.lt_succ_of_le (Nat.and_le_right ..)
      by_cases hz : count6 s.regs.rcx = 0 <;> by_cases ho : count6 s.regs.rcx = 1 <;>
        simp only [← count6.eq_def, lt, hz, ho, ite_true, ite_false, Kraken.Effects.All, BitVec.ushiftRight_zero, Nat.reduceEqDiff, Nat.reduceLT]
      all_goals intros; exact Eventually.done _ ⟨rfl,rfl,rfl⟩

theorem autom_target_test (s : MachineData) :
    AutomAt 46 s fun t => t.pc = automExe.addrOf (if s.regs.rdx.toBitVec.getLsbD 0 then 48 else 61) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    apply automBranch (cc := .e) (label := "Aac") _ rfl (dest := 61) rfl
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp]
    have eq (x : BitVec 64) : x.setWidth 8 &&& 1#8 = 0#8 ↔ x[0] = false := by
      have finite : ∀ u : BitVec 8, u &&& 1#8 = 0#8 ↔ u[0] = false := by decide +kernel
      simpa using finite (x.setWidth 8)
    simp only [show BitVec.ofNat 8 s.regs.rdx.toNat = s.regs.rdx.toBitVec.setWidth 8 by rfl,eq]
    cases s.regs.rdx.toBitVec[0] <;> rfl

end NautyVerified.Standalone
