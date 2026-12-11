import Kraken.Tactics
import NontrivialReference
import SplitMemory

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty Std Kraken.X64.Parser

set_option maxRecDepth 4000

local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout

def countSlot (base index : UInt64) : BitVec 64 :=
  base.toBitVec + index.toBitVec * 4#64

private theorem countStore (s : MachineData) (base : UInt64) (old : Int)
    (baseAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-64)) 8 =
      some (base.toNat : Int))
    (countAt : Mem.loadInt s.dmem (countSlot base s.regs.r8) 4 = some old) :
    NontrivialAt 237 s fun t =>
      t.pc = nontrivialExe.addrOf 239 ∧
      t.data.regs = {s.regs with rax := base} ∧
      t.data.dmem = Mem.storeInt s.dmem (countSlot base s.regs.r8) 4
        (s.regs.r9.toBitVec.setWidth 32).toInt := by
  have disp : (-64 : Int64).toInt = -64 :=
    Int64.toInt_neg_ofNat_of_le (n := 64) (by decide)
  unfold countSlot at countAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      MachineData.load, Width.bytes, Width.bits, Kraken.Effects.All_require_read_access,
      disp, baseAt, BitVec.ofInt_natCast, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofInt_mul,
        BitVec.ofNat_uInt64ToNat, Int64.toInt_zero, BitVec.add_zero,
        show BitVec.ofInt 64 0 = 0#64 from rfl,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
        MachineData.store, Kraken.Effects.All_require_write_access, countAt,
        Kraken.Effects.All]
      apply Eventually.done
      exact ⟨congrArg nontrivialExe.addrOf (show 238 + 1 = 239 from rfl), rfl, rfl⟩

private theorem bucketIncrement (s : MachineData) (base : UInt64) (old : BitVec 32)
    (baseAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8 =
      some (base.toNat : Int))
    (valueAt : Mem.loadInt s.dmem (countSlot base s.regs.r9) 4 = some (old.toNat : Int)) :
    NontrivialAt 239 s fun t =>
      t.pc = nontrivialExe.addrOf 241 ∧
      t.data.regs = {s.regs with rax := base} ∧
      t.data.dmem = Mem.storeInt s.dmem (countSlot base s.regs.r9) 4 (old + 1#32).toInt := by
  have disp : (-112 : Int64).toInt = -112 :=
    Int64.toInt_neg_ofNat_of_le (n := 112) (by decide)
  unfold countSlot at valueAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      MachineData.load, Width.bytes, Width.bits, Kraken.Effects.All_require_read_access,
      disp, baseAt, BitVec.ofInt_natCast, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofInt_mul,
        BitVec.ofNat_uInt64ToNat, Int64.toInt_zero, BitVec.add_zero,
        show BitVec.ofInt 64 0 = 0#64 from rfl,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
        MachineData.load, MachineData.store, Kraken.Effects.All_require_read_access,
        Kraken.Effects.All_require_write_access, valueAt, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
        Kraken.Effects.All]
      apply Eventually.done
      exact ⟨congrArg nontrivialExe.addrOf (show 240 + 1 = 241 from rfl), rfl, rfl⟩

/-- Record the current vertex's count and increment its count bucket. The
count slot and bucket locations are native 32-bit entries. -/
theorem linked_refine_record_count (s : MachineData) (counts buckets : UInt64) (old : BitVec 32)
    (countsAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-64)) 8 =
      some (counts.toNat : Int))
    (bucketsAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8 =
      some (buckets.toNat : Int))
    (countAt : ∃ value, Mem.loadInt s.dmem (countSlot counts s.regs.r8) 4 = some value)
    (bucketAt : Mem.loadInt s.dmem (countSlot buckets s.regs.r9) 4 = some (old.toNat : Int))
    (baseApart : ByteDisjoint (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8
      (countSlot counts s.regs.r8) 4)
    (bucketApart : ByteDisjoint (countSlot buckets s.regs.r9) 4 (countSlot counts s.regs.r8) 4) :
    NontrivialAt 237 s fun t =>
      t.pc = nontrivialExe.addrOf 241 ∧
      t.data.regs = {s.regs with rax := buckets} ∧
      t.data.dmem = Mem.storeInt
        (Mem.storeInt s.dmem (countSlot counts s.regs.r8) 4 (s.regs.r9.toBitVec.setWidth 32).toInt)
        (countSlot buckets s.regs.r9) 4 (old + 1#32).toInt := by
  obtain ⟨value, countAt⟩ := countAt
  refine eventually_trans _ _ _ _ (countStore s counts value countsAt countAt) ?_
  rintro ⟨d, address⟩ ⟨pc, regs, hm⟩
  change address = nontrivialExe.addrOf 239 at pc
  subst address
  have baseAt' : Mem.loadInt d.dmem (d.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8 =
      some (buckets.toNat : Int) := by
    rw [hm, regs, load_store_other _ _ _ _ _ _ baseApart]
    exact bucketsAt
  have bucketAt' : Mem.loadInt d.dmem (countSlot buckets d.regs.r9) 4 =
      some (old.toNat : Int) := by
    rw [hm, regs, load_store_other _ _ _ _ _ _ bucketApart]
    exact bucketAt
  refine eventually_weaken _ _ _ _ ?_ (bucketIncrement d buckets old baseAt' bucketAt')
  intro t ht
  obtain ⟨pc, regs', hm'⟩ := ht
  exact ⟨pc, by rw [regs', regs], by rw [hm', hm, regs]⟩

/-- The linked per-vertex loop computes the HexGraphIso neighbour count,
stores it at the current cell position, and increments the corresponding
bucket. The row and splitter bitmap enter in the native dense format. -/
theorem linked_refine_count_and_record {n : Nat} (s : MachineData) (row work : VSet n)
    (counts buckets : UInt64) (old : BitVec 32)
    (positive : 0 < n) (fits : n < 2^31)
    (remaining : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 ((n+63)/64))
    (zeroCount : s.regs.r9 = 0)
    (memory : CountWordsAt s.dmem s.regs.rdi s.regs.rsi
      (denseCountWords row.toNat work.toNat ((n+63)/64)))
    (countsAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-64)) 8 =
      some (counts.toNat : Int))
    (bucketsAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8 =
      some (buckets.toNat : Int))
    (countAt : ∃ value, Mem.loadInt s.dmem (countSlot counts s.regs.r8) 4 = some value)
    (bucketAt : Mem.loadInt s.dmem (countSlot buckets (UInt64.ofNat (work.cardInter row))) 4 =
      some (old.toNat : Int))
    (baseApart : ByteDisjoint (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8
      (countSlot counts s.regs.r8) 4)
    (bucketApart : ByteDisjoint (countSlot buckets (UInt64.ofNat (work.cardInter row))) 4
      (countSlot counts s.regs.r8) 4) :
    NontrivialAt 222 s fun t =>
      t.pc = nontrivialExe.addrOf 241 ∧ t.data.regs.r9 = UInt64.ofNat (work.cardInter row) ∧
      t.data.dmem = Mem.storeInt
        (Mem.storeInt s.dmem (countSlot counts s.regs.r8) 4 (work.cardInter row : Int))
        (countSlot buckets (UInt64.ofNat (work.cardInter row))) 4 (old + 1#32).toInt ∧
      countPreserved t.data.regs = countPreserved s.regs := by
  have countFits : work.cardInter row < 2^31 := by
    rw [VSet.cardInter_eq]
    exact Nat.lt_of_le_of_lt (work.inter row).card_le fits
  refine eventually_trans _ _ _ _
    (linked_refine_count_cardInter s row work positive (by omega) remaining zeroCount memory) ?_
  rintro ⟨data, address⟩ ⟨pc, hm, _, r9, rbp, r8, keep⟩
  change address = nontrivialExe.addrOf 237 at pc
  subst address
  have countsAt' : Mem.loadInt data.dmem (data.regs.rbp.toBitVec + BitVec.ofInt 64 (-64)) 8 =
      some (counts.toNat : Int) := by
    rw [hm, rbp]
    exact countsAt
  have bucketsAt' : Mem.loadInt data.dmem (data.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8 =
      some (buckets.toNat : Int) := by
    rw [hm, rbp]
    exact bucketsAt
  have countAt' : ∃ value, Mem.loadInt data.dmem (countSlot counts data.regs.r8) 4 = some value := by
    rw [hm, r8]
    exact countAt
  have bucketAt' : Mem.loadInt data.dmem (countSlot buckets data.regs.r9) 4 = some (old.toNat : Int) := by
    rw [hm, r9]
    exact bucketAt
  have baseApart' : ByteDisjoint (data.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8
      (countSlot counts data.regs.r8) 4 := by
    rw [rbp, r8]
    exact baseApart
  have bucketApart' : ByteDisjoint (countSlot buckets data.regs.r9) 4 (countSlot counts data.regs.r8) 4 := by
    rw [r9, r8]
    exact bucketApart
  refine eventually_weaken _ _ _ _ ?_
    (linked_refine_record_count data counts buckets old countsAt' bucketsAt' countAt' bucketAt'
      baseApart' bucketApart')
  intro t ht
  obtain ⟨pc, regs, mem⟩ := ht
  refine ⟨pc, ?_, ?_, ?_⟩
  · rw [regs]
    exact r9
  · rw [mem, hm, r8, r9]
    have countValue : ((UInt64.ofNat (work.cardInter row)).toBitVec.setWidth 32).toInt =
        (work.cardInter row : Int) := by
      change ((BitVec.ofNat 64 (work.cardInter row)).setWidth 32).toInt = _
      rw [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64), ← BitVec.ofInt_natCast]
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [countValue]
  · rw [regs]
    exact keep

end NautyVerified.Standalone
