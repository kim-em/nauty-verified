import AutomLoop

namespace NautyVerified.Standalone
open Autom
variable [Kraken.WellFormedLayout automProgram]

theorem autom_row_guard (s : MachineData) (i n : Nat)
    (idx : s.regs.rbx = .ofNat i) (count : s.regs.r14 = .ofNat n)
    (ib : i < 2^31) (nb : n < 2^31) :
    AutomAt 11 s fun t => t.pc = automExe.addrOf (if i < n then 13 else 58) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have sx (k : Nat) (h : k < 2^31) : (BitVec.ofNat 32 k).toInt = (k : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have diff : (BitVec.ofNat 32 i - BitVec.ofNat 32 n).toInt = (i : Int) - n := by
    rw [BitVec.toInt_sub,sx _ ib,sx _ nb,Int.bmod_eq_of_le] <;> omega
  have sign : (BitVec.ofNat 32 i - BitVec.ofNat 32 n).msb = decide (i < n) := by
    rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, diff]
    have eq : (i : Int) - n < 0 ↔ i < n := by omega
    simp only [eq]
  unfold AutomAt
  sym => kstep 1; tactic =>
    apply automBranch (cc := .ge) (label := "Aa5") _ rfl (dest := 58) rfl
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,idx,count,
      Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),sx _ ib,sx _ nb,sign,diff]
    by_cases h : i < n <;> simp [h, show (n ≤ i) ↔ ¬i < n by omega]

theorem autom_perm_row (s : MachineData) (v : Nat) (vb : v < 2^31)
    (read : Mem.loadInt s.dmem (s.regs.rsi.toBitVec + s.regs.rbx.toBitVec * 4#64) 4 = some (v : Int)) :
    AutomAt 13 s fun t => t.pc = automExe.addrOf 17 ∧
      t.data.regs = {s.regs with
        r10 := .ofBitVec (s.regs.rdi.toBitVec + ((BitVec.ofNat 64 v * s.regs.r12.toBitVec) * 8#64))
        r11 := 0} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    autom_access
    rw [read]
    simp only [Kraken.Effects.All]
    have sx : (BitVec.ofInt 32 (v : Int)).toInt = v :=
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    try simp only [BitVec.signExtend_eq, sx]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      sym => kstep 1; tactic =>
        autom_access
        sym => kstep 1; tactic =>
          apply Eventually.done
          refine ⟨rfl,?_,rfl⟩
          simp (config := {zetaDelta := true})
          have eq : (BitVec.ofNat 32 v).signExtend 64 = BitVec.ofNat 64 v := by
            apply BitVec.toInt_inj.mp
            rw [BitVec.toInt_signExtend_of_le (by decide)]
            exact sx.trans (BitVec.toInt_ofInt_eq_self (w := 64) (n := (v : Int)) (by decide) (by omega) (by omega)).symm
          rw [eq]
          rfl

theorem autom_directed_guard (s : MachineData) :
    AutomAt 17 s fun t => t.pc = automExe.addrOf (if s.regs.r13.toBitVec.setWidth 32 = 0 then 19 else 26) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    apply automBranch (cc := .ne) (label := "A4e") _ rfl (dest := 26) rfl
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp]
    rfl


theorem autom_triangle_index (s : MachineData) (i : Nat) (ib : i < 2^31)
    (idx : s.regs.rbx = .ofNat i) :
    AutomAt 19 s fun t => t.pc = automExe.addrOf 23 ∧
      t.data.regs = {s.regs with
        r11 := .ofNat (i/64)
        rax := .ofBitVec 0x7fffffffffffffff#64
        rcx := .ofNat i} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 2; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    repeat' apply And.intro
    all_goals sym => kstep 2; tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      simp (config := {zetaDelta := true}) [idx, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),
        Nat.mod_eq_of_lt (show i < 4294967296 by omega)]
      rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega : i < 2^32)]
      refine ⟨rfl,UInt64.toBitVec_inj.mp ?_⟩
      apply BitVec.eq_of_toNat_eq
      change (i%2^64) >>> 6 = (i/64)%2^64
      rw [Nat.shiftRight_eq_div_pow]
      omega

theorem autom_triangle_shift (s : MachineData) :
    AutomAt 23 s fun t => t.pc = automExe.addrOf 24 ∧
      t.data.regs = {s.regs with rax := .ofBitVec (s.regs.rax.toBitVec >>> count6 s.regs.rcx)} ∧
      t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    have lt : count6 s.regs.rcx < 64 := Nat.lt_succ_of_le (Nat.and_le_right ..)
    by_cases hz : count6 s.regs.rcx = 0 <;> by_cases ho : count6 s.regs.rcx = 1 <;>
      simp only [← count6.eq_def, lt, hz, ho, ite_true, ite_false,
        Kraken.Effects.All, BitVec.ushiftRight_zero, Nat.reduceEqDiff, Nat.reduceLT]
    all_goals intros; exact Eventually.done _ ⟨rfl,rfl,rfl⟩

theorem autom_triangle_load (s : MachineData) (x : Word)
    (read : Mem.loadInt s.dmem (s.regs.r9.toBitVec + s.regs.r11.toBitVec * 8#64) 8 = some (x.toNat : Int)) :
    AutomAt 24 s fun t => t.pc = automExe.addrOf 28 ∧
      t.data.regs = {s.regs with rax := .ofBitVec (x &&& s.regs.rax.toBitVec)} ∧ t.data.dmem = s.dmem := by
  unfold AutomAt
  sym => kstep 1; tactic =>
    autom_access
    rw [read]
    simp [Kraken.Effects.All]
    repeat' apply And.intro
    all_goals sym => kstep 1; tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      exact congrArg (fun val => {s.regs with rax := val}) (UInt64.and_comm ..)

end NautyVerified.Standalone
