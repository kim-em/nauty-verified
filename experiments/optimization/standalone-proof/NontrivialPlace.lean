import Kraken.Tactics
import NontrivialBounds

namespace NautyVerified.Standalone

open Std Kraken.X64.Parser

set_option maxRecDepth 4000

local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout

private theorem placeLoad (s : MachineData) (count position : BitVec 32)
    (countAt : Mem.loadInt s.dmem (countSlot s.regs.rdi s.regs.r8) 4 = some (count.toNat : Int))
    (positionAt : Mem.loadInt s.dmem (countSlot s.regs.rsi (.ofBitVec (count.setWidth 64))) 4 =
      some (position.toNat : Int)) :
    NontrivialAt 306 s fun t =>
      t.pc = nontrivialExe.addrOf 309 ∧
      t.data.regs = {s.regs with
        rax := .ofBitVec (count.setWidth 64)
        rcx := .ofBitVec (position.setWidth 64)} ∧ t.data.dmem = s.dmem := by
  unfold countSlot at countAt positionAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp only [address_size, Width.bits, Width.bytes, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat, Int64.toInt_zero,
      show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, BitVec.add_zero,
      MachineData.load, Kraken.Effects.All_require_read_access, countAt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
        Int64.toInt_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, BitVec.add_zero,
        MachineData.load, Kraken.Effects.All_require_read_access, positionAt, BitVec.ofInt_natCast,
        BitVec.ofNat_toNat, Kraken.Effects.All]
      apply Eventually.done
      exact ⟨congrArg nontrivialExe.addrOf (show 308 + 1 = 309 from rfl), rfl, rfl⟩

private theorem placeIncrement (s : MachineData) (position : BitVec 32)
    (positionAt : Mem.loadInt s.dmem (countSlot s.regs.rsi s.regs.rax) 4 = some (position.toNat : Int)) :
    NontrivialAt 309 s fun t =>
      t.pc = nontrivialExe.addrOf 310 ∧ t.data.regs = s.regs ∧
      t.data.dmem = Mem.storeInt s.dmem (countSlot s.regs.rsi s.regs.rax) 4 (position + 1#32).toInt := by
  unfold countSlot at positionAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp only [address_size, Width.bits, Width.bytes, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat, Int64.toInt_zero,
      show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, BitVec.add_zero,
      MachineData.load, Kraken.Effects.All_require_read_access, positionAt,
      MachineData.store, Kraken.Effects.All_require_write_access,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
    apply Eventually.done
    exact ⟨congrArg nontrivialExe.addrOf (show 309 + 1 = 310 from rfl), rfl, rfl⟩

private theorem placeStore (s : MachineData) (label : BitVec 32) (old : Int)
    (labelAt : Mem.loadInt s.dmem (countSlot s.regs.rbx s.regs.r8) 4 = some (label.toNat : Int))
    (permAt : Mem.loadInt s.dmem (countSlot s.regs.rdx s.regs.rcx) 4 = some old) :
    NontrivialAt 310 s fun t =>
      t.pc = nontrivialExe.addrOf 312 ∧
      t.data.regs = {s.regs with rax := .ofBitVec (label.setWidth 64)} ∧
      t.data.dmem = Mem.storeInt s.dmem (countSlot s.regs.rdx s.regs.rcx) 4 label.toInt := by
  unfold countSlot at labelAt permAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp only [address_size, Width.bits, Width.bytes, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat, Int64.toInt_zero,
      show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, BitVec.add_zero,
      MachineData.load, Kraken.Effects.All_require_read_access, labelAt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
        Int64.toInt_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, BitVec.add_zero,
        MachineData.store, Kraken.Effects.All_require_write_access, permAt, Kraken.Effects.All]
      apply Eventually.done
      refine ⟨congrArg nontrivialExe.addrOf (show 311 + 1 = 312 from rfl), rfl, ?_⟩
      simp only [BitVec.ofNat_toNat]
      have narrow : (label.setWidth 64).setWidth 32 = label := by
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      simp only [BitVec.setWidth_eq, narrow, countSlot]

/-- One stable counting-sort placement. Read the vertex's count and the
current cursor for that bucket, advance the cursor, then write the label at
the original cursor in the redistribution buffer. -/
theorem linked_refine_place_counted_vertex (s : MachineData) (count position label : BitVec 32)
    (countAt : Mem.loadInt s.dmem (countSlot s.regs.rdi s.regs.r8) 4 = some (count.toNat : Int))
    (positionAt : Mem.loadInt s.dmem (countSlot s.regs.rsi (.ofBitVec (count.setWidth 64))) 4 =
      some (position.toNat : Int))
    (labelAt : Mem.loadInt s.dmem (countSlot s.regs.rbx s.regs.r8) 4 = some (label.toNat : Int))
    (permAt : ∃ old, Mem.loadInt s.dmem (countSlot s.regs.rdx (.ofBitVec (position.setWidth 64))) 4 = some old)
    (labelApart : ByteDisjoint (countSlot s.regs.rbx s.regs.r8) 4
      (countSlot s.regs.rsi (.ofBitVec (count.setWidth 64))) 4)
    (permApart : ByteDisjoint (countSlot s.regs.rdx (.ofBitVec (position.setWidth 64))) 4
      (countSlot s.regs.rsi (.ofBitVec (count.setWidth 64))) 4) :
    NontrivialAt 306 s fun t =>
      t.pc = nontrivialExe.addrOf 312 ∧
      t.data.regs = {s.regs with
        rax := .ofBitVec (label.setWidth 64)
        rcx := .ofBitVec (position.setWidth 64)} ∧
      t.data.dmem = Mem.storeInt
        (Mem.storeInt s.dmem (countSlot s.regs.rsi (.ofBitVec (count.setWidth 64))) 4
          (position + 1#32).toInt)
        (countSlot s.regs.rdx (.ofBitVec (position.setWidth 64))) 4 label.toInt := by
  obtain ⟨old, permAt⟩ := permAt
  refine eventually_trans _ _ _ _ (placeLoad s count position countAt positionAt) ?_
  rintro ⟨first, address⟩ ⟨pc, regs, mem⟩
  change address = nontrivialExe.addrOf 309 at pc
  subst address
  have positionAt' : Mem.loadInt first.dmem (countSlot first.regs.rsi first.regs.rax) 4 =
      some (position.toNat : Int) := by
    rw [mem, regs]
    exact positionAt
  refine eventually_trans _ _ _ _ (placeIncrement first position positionAt') ?_
  rintro ⟨second, address⟩ ⟨pc, regs', mem'⟩
  change address = nontrivialExe.addrOf 310 at pc
  subst address
  rw [mem, regs] at mem'
  rw [regs] at regs'
  have labelAt' : Mem.loadInt second.dmem (countSlot second.regs.rbx second.regs.r8) 4 =
      some (label.toNat : Int) := by
    rw [mem', regs', load_store_other _ _ _ _ _ _ labelApart]
    exact labelAt
  have permAt' : Mem.loadInt second.dmem (countSlot second.regs.rdx second.regs.rcx) 4 =
      some old := by
    rw [mem', regs', load_store_other _ _ _ _ _ _ permApart]
    exact permAt
  refine eventually_weaken _ _ _ _ ?_ (placeStore second label old labelAt' permAt')
  intro t ht
  obtain ⟨pc, regs'', mem''⟩ := ht
  exact ⟨pc, by rw [regs'', regs'], by rw [mem'', mem', regs']⟩

/-- Copy one computed redistribution slot back to the label array. -/
theorem linked_refine_copy_counted_vertex (s : MachineData) (label : BitVec 32) (old : Int)
    (permAt : Mem.loadInt s.dmem (countSlot s.regs.rdx s.regs.r8) 4 = some (label.toNat : Int))
    (labelAt : Mem.loadInt s.dmem (countSlot s.regs.rbx s.regs.r8) 4 = some old) :
    NontrivialAt 316 s fun t =>
      t.pc = nontrivialExe.addrOf 319 ∧
      t.data.regs = {s.regs with rax := .ofBitVec (label.setWidth 64)} ∧
      t.data.dmem = Mem.storeInt s.dmem (countSlot s.regs.rbx s.regs.r8) 4 label.toInt := by
  unfold countSlot at permAt labelAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp only [address_size, Width.bits, Width.bytes, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat, Int64.toInt_zero,
      show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, BitVec.add_zero,
      MachineData.load, Kraken.Effects.All_require_read_access, permAt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
        Int64.toInt_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, BitVec.add_zero,
        MachineData.store, Kraken.Effects.All_require_write_access, labelAt, Kraken.Effects.All]
      apply Eventually.done
      refine ⟨congrArg nontrivialExe.addrOf (show 318 + 1 = 319 from rfl), rfl, ?_⟩
      have narrow : (label.setWidth 64).setWidth 32 = label := by
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, narrow, countSlot]

end NautyVerified.Standalone
