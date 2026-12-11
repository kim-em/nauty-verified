import DenseRows
import NontrivialEntry
import LinkedSearch

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

theorem search_count_cell_vertex {n : Nat} (s : MachineData) (ctx : Ctx n)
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
    (rowImage : DenseRowAt s.dmem
      (rowAddress graph (BitVec.ofNat 32 lab[cell1+offset]!) (BitVec.ofNat 32 ((n+63)/64)))
      ((n+63)/64) ctx.g[lab[cell1+offset]!]!)
    (splitterImage : DenseRowAt s.dmem work ((n+63)/64) splitter)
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
    Eventually (step1 LinkedSearch.executable) (fun t =>
      t.pc = nontrivialExe.addrOf 241 ∧ ∃ count : Nat,
        (countsOf ctx lab splitter cell1 cell2)[offset]? = some count ∧
        t.data.regs.r9 = UInt64.ofNat count ∧
        t.data.dmem = Mem.storeInt
          (Mem.storeInt s.dmem (countSlot counts (UInt64.ofNat (cell1+offset))) 4 (count : Int))
          (countSlot buckets (UInt64.ofNat count)) 4 (old + 1#32).toInt ∧
        countPreserved t.data.regs = countPreserved s.regs) ⟨s, nontrivialExe.addrOf 214⟩ := by
  apply LinkedSearch.refine_execution
  exact linked_refine_count_cell_vertex s ctx lab splitter cell1 cell2 offset graph work counts
    buckets old positive fits inside vFits current labelAt wordsAt graphAt workAt
    (countWords_of_rows _ _ _ _ _ _ rowImage splitterImage) countsAt bucketsAt countAt bucketAt
    baseApart bucketApart

end NautyVerified.Standalone
