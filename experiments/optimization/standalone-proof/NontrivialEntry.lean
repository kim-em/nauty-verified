import Kraken.Tactics
import NontrivialBucket

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty Std Kraken.X64.Parser

set_option maxRecDepth 4000

local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout

def rowAddress (graph : UInt64) (v words : BitVec 32) : UInt64 :=
  .ofBitVec (graph.toBitVec + v.setWidth 64 * words.setWidth 64 * 8#64)

private theorem nativeCountEntry (s : MachineData) (graph work : UInt64) (v words : BitVec 32)
    (labelAt : Mem.loadInt s.dmem (countSlot s.regs.rbx s.regs.r8) 4 = some (v.toNat : Int))
    (wordsAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 32) 4 =
      some (words.toNat : Int))
    (graphAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-48)) 8 =
      some (graph.toNat : Int))
    (workAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-104)) 8 =
      some (work.toNat : Int)) :
    NontrivialAt 214 s fun t =>
      t.pc = nontrivialExe.addrOf 222 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rdi = rowAddress graph v words ∧ t.data.regs.rsi = work ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = words ∧ t.data.regs.r9 = 0 ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r8 = s.regs.r8 ∧
      countPreserved t.data.regs = countPreserved s.regs := by
  have dispGraph : (-48 : Int64).toInt = -48 :=
    Int64.toInt_neg_ofNat_of_le (n := 48) (by decide)
  have dispWork : (-104 : Int64).toInt = -104 :=
    Int64.toInt_neg_ofNat_of_le (n := 104) (by decide)
  unfold countSlot at labelAt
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
        BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
        BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
        show (32 : Int64).toInt = 32 from rfl,
        MachineData.load, Kraken.Effects.All_require_read_access, wordsAt,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
      sym => kstep 2; tactic =>
        simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
          BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
          BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, dispGraph,
          MachineData.load, Kraken.Effects.All_require_read_access, graphAt,
          BitVec.ofInt_natCast, Kraken.Effects.All]
        sym => kstep 2; tactic =>
          simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
            BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
            BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, dispWork,
            MachineData.load, Kraken.Effects.All_require_read_access, workAt,
            BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
          sym => kstep 1; tactic =>
            simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
              BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
              BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
              show (32 : Int64).toInt = 32 from rfl,
              MachineData.load, Kraken.Effects.All_require_read_access, wordsAt,
              BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
            sym => kstep 1; tactic =>
              apply Eventually.done
              refine ⟨congrArg nontrivialExe.addrOf (show 221 + 1 = 222 from rfl),
                rfl, ?_, rfl, ?_, ?_, rfl, rfl, rfl⟩
              · simp (config := {zetaDelta := true}) only [rowAddress, BitVec.ofInt_mul,
                  BitVec.ofInt_toInt, BitVec.ofInt_natCast, Int64.toInt_zero,
                  show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
              · rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
              · simp (config := {zetaDelta := true}) only [BitVec.xor_self]
                rfl

/-- From the current cell label, the native non-singleton path finds the
graph row, computes the corresponding element of `countsOf`, stores it,
and increments the appropriate bucket. The splitter bitmap is already
available at the frame's workset pointer. -/
theorem linked_refine_count_cell_vertex {n : Nat} (s : MachineData) (ctx : Ctx n)
    (lab : Array Nat) (splitter : VSet n) (cell1 cell2 offset : Nat)
    (graph work counts buckets : UInt64) (old : BitVec 32)
    (positive : 0 < n) (fits : n < 2^31) (inside : offset < cell2 + 1 - cell1)
    (vFits : lab[cell1+offset]! < n)
    (current : s.regs.r8 = UInt64.ofNat (cell1+offset))
    (labelAt : Mem.loadInt s.dmem (countSlot s.regs.rbx s.regs.r8) 4 =
      some (lab[cell1+offset]! : Int))
    (wordsAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 32) 4 =
      some (((n+63)/64 : Nat) : Int))
    (graphAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-48)) 8 =
      some (graph.toNat : Int))
    (workAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-104)) 8 =
      some (work.toNat : Int))
    (memory : CountWordsAt s.dmem
      (rowAddress graph (BitVec.ofNat 32 lab[cell1+offset]!) (BitVec.ofNat 32 ((n+63)/64))) work
      (denseCountWords ctx.g[lab[cell1+offset]!]!.toNat splitter.toNat ((n+63)/64)))
    (countsAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-64)) 8 =
      some (counts.toNat : Int))
    (bucketsAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8 =
      some (buckets.toNat : Int))
    (countAt : ∃ value, Mem.loadInt s.dmem (countSlot counts s.regs.r8) 4 = some value)
    (bucketAt : Mem.loadInt s.dmem
      (countSlot buckets (UInt64.ofNat (splitter.cardInter ctx.g[lab[cell1+offset]!]!))) 4 =
      some (old.toNat : Int))
    (baseApart : ByteDisjoint (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8
      (countSlot counts s.regs.r8) 4)
    (bucketApart : ByteDisjoint
      (countSlot buckets (UInt64.ofNat (splitter.cardInter ctx.g[lab[cell1+offset]!]!))) 4
      (countSlot counts s.regs.r8) 4) :
    NontrivialAt 214 s fun t =>
      t.pc = nontrivialExe.addrOf 241 ∧ ∃ count : Nat,
        (countsOf ctx lab splitter cell1 cell2)[offset]? = some count ∧
        t.data.regs.r9 = UInt64.ofNat count ∧
        t.data.dmem = Mem.storeInt
          (Mem.storeInt s.dmem (countSlot counts (UInt64.ofNat (cell1+offset))) 4 (count : Int))
          (countSlot buckets (UInt64.ofNat count)) 4 (old + 1#32).toInt ∧
        countPreserved t.data.regs = countPreserved s.regs := by
  have wordFits : (n+63)/64 < 2^32 := by omega
  have labelAt' : Mem.loadInt s.dmem (countSlot s.regs.rbx s.regs.r8) 4 =
      some ((BitVec.ofNat 32 lab[cell1+offset]!).toNat : Int) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lab[cell1+offset]! < 2^32 by omega)]
    exact labelAt
  have wordsAt' : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 32) 4 =
      some ((BitVec.ofNat 32 ((n+63)/64)).toNat : Int) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wordFits]
    exact wordsAt
  refine eventually_trans _ _ _ _
    (nativeCountEntry s graph work _ _ labelAt' wordsAt' graphAt workAt) ?_
  rintro ⟨data, address⟩ ⟨pc, hm, rdi, rsi, rcx, r9, rbp, r8, kept⟩
  change address = nontrivialExe.addrOf 222 at pc
  subst address
  have image : CountWordsAt data.dmem data.regs.rdi data.regs.rsi
      (denseCountWords ctx.g[lab[cell1+offset]!]!.toNat splitter.toNat ((n+63)/64)) := by
    rw [hm, rdi, rsi]
    exact memory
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
  have bucketAt' : Mem.loadInt data.dmem
      (countSlot buckets (UInt64.ofNat (splitter.cardInter ctx.g[lab[cell1+offset]!]!))) 4 =
      some (old.toNat : Int) := by
    rw [hm]
    exact bucketAt
  have baseApart' : ByteDisjoint (data.regs.rbp.toBitVec + BitVec.ofInt 64 (-112)) 8
      (countSlot counts data.regs.r8) 4 := by
    rw [rbp, r8]
    exact baseApart
  have bucketApart' : ByteDisjoint
      (countSlot buckets (UInt64.ofNat (splitter.cardInter ctx.g[lab[cell1+offset]!]!))) 4
      (countSlot counts data.regs.r8) 4 := by
    rw [r8]
    exact bucketApart
  refine eventually_weaken _ _ _ _ ?_
    (linked_refine_count_and_record data ctx.g[lab[cell1+offset]!]! splitter counts buckets old
      positive fits rcx r9 image countsAt' bucketsAt' countAt' bucketAt' baseApart' bucketApart')
  intro t ht
  obtain ⟨pc, result, mem, keep⟩ := ht
  refine ⟨pc, splitter.cardInter ctx.g[lab[cell1+offset]!]!, ?_, result, ?_, keep.trans kept⟩
  · simp [countsOf, inside]
  · rw [mem, hm, r8, current]

end NautyVerified.Standalone
