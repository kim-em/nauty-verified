import AutomFlow

namespace NautyVerified.Standalone
open Autom
variable [Kraken.WellFormedLayout automProgram]

def wordFrame (r : Reg64s) := {automFrame r with r8 := 0, r11 := 0}

def wordPermBase (r : Reg64s) (w : Nat) : UInt64 :=
  .ofBitVec (r.rsi.toBitVec + (BitVec.ofNat 64 w <<< (8 : Nat)))

def wordTest (p : Nat → Nat → BitVec 32) (row : Nat → Word) (piece : Nat → Word) (w : Nat) :=
  scanBits (piece w) (automTest (p w) row)

/-- Run a nonempty suffix of one row. The first word may already have been
    masked. Subsequent words come from successive eight-byte graph slots. -/
theorem autom_word_loop (orig : MachineData) (m start : Nat) (mb : m < 2^63)
    (piece : Nat → Word) (p : Nat → Nat → BitVec 32) (row : Nat → Word)
    (source : ∀ w, start < w → w < m →
      Mem.loadInt orig.dmem (orig.regs.r9.toBitVec + BitVec.ofNat 64 w * 8#64) 8 =
        some ((piece w).toNat : Int))
    (reads : ∀ w, start ≤ w → w < m →
      AutomReads {orig with regs := {orig.regs with r8 := wordPermBase orig.regs w}}
        (piece w) (p w) row)
    (w left : Nat) (lower : start ≤ w) (total : w+left+1 = m) (s : MachineData)
    (inv : wordFrame s.regs = wordFrame orig.regs) (mem : s.dmem = orig.dmem)
    (idx : s.regs.r11 = .ofNat w) (sz : s.regs.r12 = .ofNat m) (ax : s.regs.rax.toBitVec = piece w) :
    AutomAt 29 s fun t =>
      t.pc = automExe.addrOf (if (List.range' w (left+1)).all (wordTest p row piece) then 55 else 61) ∧
      wordFrame t.data.regs = wordFrame orig.regs ∧ t.data.dmem = orig.dmem := by
  induction left generalizing w s with
  | _ =>
    have live : w < m := by omega
    refine automChain (autom_chunk_ptr s) ?_
    rintro a ⟨pcA,ra,ma⟩
    apply automAtPc (pcA.trans (automLabelPC (i := 32) (label := "A5c") rfl).symm)
    refine automChain (autom_bit_loop a.data (piece w) (p w) row ?_ ?_) ?_
    · rw [ra]; exact ax
    · intro k hit
      have h := reads w lower live k hit
      rw [ma,mem,ra]
      have rsi : s.regs.rsi = orig.regs.rsi := by simpa only [wordFrame,automFrame] using congrArg Reg64s.rsi inv
      have r10 : s.regs.r10 = orig.regs.r10 := by simpa only [wordFrame,automFrame] using congrArg Reg64s.r10 inv
      simpa only [wordPermBase,idx,rsi,r10,show (UInt64.ofNat w).toBitVec = BitVec.ofNat 64 w from rfl] using h
    rintro b ⟨pcB,rb,mbit⟩
    have fb : wordFrame b.data.regs = wordFrame orig.regs := by
      have h := congrArg (fun r : Reg64s => {r with r8 := 0,r11 := 0}) rb
      rw [ra] at h
      exact h.trans inv
    have memB := mbit.trans (ma.trans mem)
    rw [List.range'_succ, List.all_cons]
    by_cases pass : wordTest p row piece w = true
    · change scanBits (piece w) (automTest (p w) row) = true at pass
      simp only [pass,ite_true] at pcB
      simp only [wordTest,pass,Bool.true_and]
      apply automAtPc (pcB.trans (automLabelPC (i := 51) (label := "A92") rfl).symm)
      have idxB : b.data.regs.r11 = .ofNat w :=
        (congrArg Reg64s.r11 rb).trans (by rw [ra]; exact idx)
      have szB : b.data.regs.r12 = .ofNat m :=
        (congrArg Reg64s.r12 rb).trans (by rw [ra]; exact sz)
      refine automChain (autom_next_word b.data w m idxB szB (by omega) (by omega)) ?_
      rintro c ⟨pcC,rc,mc⟩
      have fc : wordFrame c.data.regs = wordFrame orig.regs := by rw [rc]; exact fb
      have memC := mc.trans memB
      first
      | have last : ¬w+1 < m := by omega
        simp only [last,ite_false] at pcC
        exact Eventually.done _ ⟨pcC,fc,memC⟩
      | rename_i remaining ih
        have more : w+1 < m := by omega
        simp only [more,ite_true] at pcC
        apply automAtPc (pcC.trans (automLabelPC (i := 26) (label := "A4e") rfl).symm)
        refine automChain (autom_word_load c.data (piece (w+1)) ?_) ?_
        · rw [memC,rc]
          have r9 : b.data.regs.r9 = orig.regs.r9 := by simpa only [wordFrame,automFrame] using congrArg Reg64s.r9 fb
          exact r9 ▸ source (w+1) (by omega) more
        rintro d ⟨pcD,rd,md⟩
        apply automAtPc (pcD.trans (automLabelPC (i := 28) (label := "A52") rfl).symm)
        apply ih (w+1) (by omega) (by omega) d.data
        · rw [rd]; exact fc
        · exact md.trans memC
        · rw [rd,rc]
        · rw [rd,rc]; exact szB
        · rw [rd]
    · have fail := Bool.eq_false_iff.mpr pass
      change scanBits (piece w) (automTest (p w) row) = false at fail
      simp only [wordTest,fail,Bool.false_eq_true,ite_false,Bool.false_and] at pcB ⊢
      exact Eventually.done _ ⟨pcB,fb,memB⟩

end NautyVerified.Standalone
