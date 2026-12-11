import AutomRow
import AutomWords

namespace NautyVerified.Standalone
open Autom
variable [Kraken.WellFormedLayout automProgram]

theorem autom_start_word (s : MachineData) (directed : Bool) (i : Nat) (rows : Nat → Nat → Word)
    (ib : i < 2^31) (idx : s.regs.rbx = .ofNat i) (initial : s.regs.r11 = 0)
    (flag : s.regs.r13.toBitVec.setWidth 32 = 0 ↔ directed = false)
    (read : Mem.loadInt s.dmem (s.regs.r9.toBitVec + BitVec.ofNat 64 (firstWord directed i) * 8#64) 8 =
      some ((rows i (firstWord directed i)).toNat : Int)) :
    AutomAt 17 s fun t => t.pc = automExe.addrOf 29 ∧
      t.data.regs.r11 = .ofNat (firstWord directed i) ∧
      t.data.regs.rax.toBitVec = chunk directed rows i (firstWord directed i) ∧
      wordFrame t.data.regs = wordFrame s.regs ∧ t.data.dmem = s.dmem := by
  refine automChain (autom_directed_guard s) ?_
  rintro a ⟨pcA,ra,ma⟩
  cases directed
  · simp only [flag.mpr rfl, ite_true] at pcA
    apply automAtPc pcA
    refine automChain (autom_triangle_index a.data i ib (ra ▸ idx)) ?_
    rintro b ⟨pcB,rb,mb⟩
    apply automAtPc pcB
    refine automChain (autom_triangle_shift b.data) ?_
    rintro c ⟨pcC,rc,mc⟩
    apply automAtPc pcC
    refine automChain (autom_triangle_load c.data (rows i (i/64)) ?_) ?_
    · rw [mc,mb,ma,rc,rb,ra]
      exact read
    rintro d ⟨pcD,rd,md⟩
    apply Eventually.done
    refine ⟨pcD.trans (automLabelPC (i := 28) (label := "A52") rfl).symm,?_,?_,?_,md.trans (mc.trans (mb.trans ma))⟩
    · rw [rd,rc,rb]; rfl
    · rw [rd,rc,rb]
      have cnt : count6 (.ofNat i) = i%64 := by
        unfold count6
        rw [show (63 : Nat) = 2^6-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        change (i%2^64%256)%64 = i%64
        omega
      simp [chunk,firstWord,cnt]
    · rw [rd,rc,rb,ra]; rfl
  · have nonzero : s.regs.r13.toBitVec.setWidth 32 ≠ 0 := fun h => Bool.noConfusion (flag.mp h)
    simp only [nonzero,ite_false] at pcA
    apply automAtPc (pcA.trans (automLabelPC (i := 26) (label := "A4e") rfl).symm)
    refine automChain (autom_word_load a.data (rows i 0) ?_) ?_
    · rw [ma,ra,initial]
      exact read
    rintro b ⟨pcB,rb,mb⟩
    apply Eventually.done
    refine ⟨pcB.trans (automLabelPC (i := 28) (label := "A52") rfl).symm,?_,?_,?_,mb.trans ma⟩
    · rw [rb,ra]; exact initial
    · rw [rb]; rfl
    · rw [rb,ra]; rfl

end NautyVerified.Standalone
