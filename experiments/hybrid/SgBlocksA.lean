import SgParts
import CellsFlags

/-!
# Blocks of `refine_sg_pure`: the loop test and the epilogue

`hide_flags` replaces the status flags of the current state by a variable before a
conditional jump; `kstep` then leaves the branch condition as a test on the variable
rather than evaluating the flags of symbolic values (which runs `Nat` division by
`whnf`).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem hide_flags [Kraken.WellFormedLayout sg] {P : MachineState → Prop} {r : Reg64s} {z : RegZmms}
    {st : StatusFlags} {df : Bool} {m : DataMem} {pc : _root_.Int64}
    (h : ∀ S : StatusFlags, S = st → Eventually (step1 sg.toExecutable) P
      ⟨{regs := r, zmms := z, status := S, df := df, dmem := m}, pc⟩) :
    Eventually (step1 sg.toExecutable) P ⟨{regs := r, zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  h st rfl

theorem msb_ofNat32 (c : Nat) (h : c < 2 ^ 31) : (BitVec.ofNat 32 c).msb = false := by
  rw [BitVec.msb_eq_decide]; simp; omega

theorem beq_zero32 (c : Nat) (h : c < 2 ^ 32) : (BitVec.ofNat 32 c == 0#32) = decide (c = 0) := by
  by_cases h0 : c = 0
  · subst h0; rfl
  · have : BitVec.ofNat 32 c ≠ 0#32 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    simp [h0, this]

theorem sw32_64' (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

variable [Kraken.WellFormedLayout sg]

/-- Instructions 38-39: leave if `nactive = 0`. -/
theorem blk_test0 (s : MachineData) (na : Nat) (hna : na < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 na) :
    At 37 s (Post (if na = 0 then 917 else 40) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbp, BitVec.and_self, setWidth_ofNat na (by omega), msb_ofNat32 na hna,
            beq_zero32 na (by omega)]
          by_cases h : na = 0
          · simp only [h, decide_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 40-42: leave if `numcells ≥ n`. -/
theorem blk_cmp (s : MachineData) (A : BitVec 64) (c : Int) (n : Nat) (hn : n < 2 ^ 31)
    (hc : -2 ^ 31 ≤ c ∧ c < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A)
    (h148 : Mem.loadInt s.dmem (A + 148#64) 4 = some ((BitVec.ofInt 32 c).toNat : Int))
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 40 s (Post (if (n : Int) ≤ c then 917 else 43)
      { s.regs with rax := .ofBitVec ((BitVec.ofInt 32 c).setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h148
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h132
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hA, sw32_64']
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofInt32 c hc.1 hc.2, toInt_ofNat32 n hn]
          by_cases h : (n : Int) ≤ c
          · simp only [h, decide_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 918-929: `longcode = MASH(longcode, numcells)`, restore the callee-saved
    registers and return. -/
theorem blk_end (s : MachineData) (A : BitVec 64) (x : BitVec 32) (b0 b1 b2 b3 b4 b5 : BitVec 64)
    (ra : _root_.Int64) (hA : s.regs.rdi.toBitVec = A)
    (h148 : Mem.loadInt s.dmem (A + 148#64) 4 = some (x.toNat : Int))
    (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4)
    (hz5 : s.zmms.zmm5 = vx b5)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 917 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rax := .ofBitVec (BitVec.setWidth 64 (x + (s.regs.rbx.toBitVec.setWidth 32 ^^^ 27421#32) &&& 32767#32)),
            rbx := .ofBitVec b0, rbp := .ofBitVec b1,
            r12 := .ofBitVec b2, r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5,
            rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h148
    kstep 11
    tactic =>
      knorm [hz0, hz1, hz2, hz3, hz4, hz5, vx_low, sw32_64']
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.SgAsm