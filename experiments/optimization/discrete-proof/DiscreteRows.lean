import Kraken.Tactics
import DiscreteProgram

namespace DiscreteMachine

local instance : Kraken.WellFormedLayout program := layout

/-- The three linked exit instructions restore both saved registers and pop
    the actual return address. All caller data memory is preserved. -/
theorem restore_return (s : MachineData) (bx r12 : UInt64) (ra : Int64)
    (savedBx : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (bx.toNat : Int))
    (savedR12 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 8) 8 = some (r12.toNat : Int))
    (savedPC : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 16) 8 = some (ra.toBitVec.toNat : Int)) :
    let exe := program.toExecutable
    Eventually (step1 exe) (fun t => t.pc = ra ∧
      t.data.regs = {s.regs with rbx := bx, r12 := r12, rsp := s.regs.rsp + 24} ∧
      t.data.dmem = s.dmem ∧ t.data.df = s.df) ⟨s, exe.addrOf 64⟩ := by
  change Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 8#64) 8 = _ at savedR12
  change Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 16#64) 8 = _ at savedPC
  dsimp only
  sym =>
    kstep 1
    tactic =>
      simp (config := {zetaDelta := true}) only [MachineData.load, Width.bytes, savedBx, Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      sym =>
        kstep 1
        tactic =>
          simp (config := {zetaDelta := true}) only [BitVec.add_assoc, MachineData.load, Width.bytes, savedR12, Kraken.Effects.All_require_read_access,
            Kraken.Effects.All]
          sym =>
            kstep 1
            tactic =>
              simp (config := {zetaDelta := true}) only [BitVec.add_assoc, MachineData.load, Width.bytes, savedPC, Kraken.Effects.All_require_read_access,
                Kraken.Effects.All]
              apply Eventually.done
              refine ⟨?_, ?_, rfl, rfl⟩ <;> simp <;> rfl

/-- A new canonical row starts at column zero, with RBX pointing to the
    input row selected by lab[i]. R11 contains the number of words per row. -/
theorem setup_row (s : MachineData) (vertex : BitVec 32)
    (label : Mem.loadInt s.dmem (s.regs.rsi.toBitVec + s.regs.r9.toBitVec * 4#64) 4 =
      some (vertex.toNat : Int)) :
    let exe := program.toExecutable
    let offset := vertex.signExtend 64 * s.regs.r11.toBitVec
    Eventually (step1 exe) (fun t => t.pc = exe.addrOf 39 ∧
      t.data.regs = {s.regs with
        rdx := 0
        rax := .ofBitVec offset
        rbx := .ofBitVec (s.regs.r12.toBitVec + offset * 8#64)} ∧
      t.data.dmem = s.dmem ∧ t.data.df = s.df) ⟨s, exe.addrOf 35⟩ := by
  dsimp only
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_mul, BitVec.add_zero,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 by rfl,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 by rfl, Width.bits,
      MachineData.load, Width.bytes, label, Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    sym => kstep 3; tactic =>
      apply Eventually.done
      refine ⟨rfl, ?_, rfl, rfl⟩
      simp (config := {zetaDelta := true})
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_mul, BitVec.ofInt_mul, BitVec.ofInt_toInt]
      change BitVec.ofNat 64 ((vertex.signExtend 64 * s.regs.r11.toBitVec).toNat) * 8#64 = _
      rw [BitVec.ofNat_toNat]
      rfl

/-- Stack and register state at the start of the row loop. The two push
    slots and the stack-passed canonical graph pointer are addressed relative
    to the incoming RSP. -/
theorem setup_search (s : MachineData) (m : BitVec 32) (canon : UInt64)
    (words : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 8#64) 4 = some (m.toNat : Int))
    (slot1 : ∃ x, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some x)
    (ptr : Mem.loadInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 s.regs.r12.toBitVec.toInt)
      (s.regs.rsp.toBitVec - 8#64 + 32#64) 8 = some (canon.toNat : Int))
    (slot2 : ∃ x, Mem.loadInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 s.regs.r12.toBitVec.toInt)
      (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 = some x) :
    let exe := program.toExecutable
    let saved := Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 s.regs.r12.toBitVec.toInt
    Eventually (step1 exe) (fun t => t.pc = exe.addrOf 32 ∧
      t.data.regs = {s.regs with
        r11 := .ofBitVec (m.signExtend 64)
        rsp := s.regs.rsp - 16
        r12 := s.regs.rdi
        rdi := canon
        r9 := 0} ∧ t.data.dmem = Mem.storeInt saved (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 s.regs.rbx.toBitVec.toInt ∧
      t.data.df = s.df) ⟨s, exe.addrOf 26⟩ := by
  dsimp only
  obtain ⟨v1, slot1⟩ := slot1
  obtain ⟨v2, slot2⟩ := slot2
  sym => kstep 1; tactic =>
    simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 by rfl,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
      MachineData.load, Width.bytes, words, Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [MachineData.store, Width.bytes, slot1,
        Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      sym => kstep 2; tactic =>
        simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          BitVec.ofNat_uInt64ToNat, BitVec.ofNat_toNat, show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 by rfl,
          show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
          MachineData.load, Width.bytes, ptr, Kraken.Effects.All_require_read_access, Kraken.Effects.All]
        sym => kstep 1; tactic =>
          simp (config := {zetaDelta := true}) only [MachineData.store, Width.bytes, slot2,
            Kraken.Effects.All_require_write_access, Kraken.Effects.All]
          sym => kstep 1; tactic =>
            apply Eventually.done
            refine ⟨rfl, ?_, ?_, rfl⟩ <;> simp (config := {zetaDelta := true}) <;> try rfl
            apply UInt64.toBitVec_inj.mp
            simp only [UInt64.toBitVec_sub, BitVec.sub_sub] <;> rfl

end DiscreteMachine
