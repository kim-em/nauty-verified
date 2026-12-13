import TrivBlocksA

/-!
# Blocks of `refine_trivial`: the cell walk and the cell end

Instructions 24-39: the loop test, the cell end `cell2 = posp[cell1]`, a singleton cell
(unlinked unless it is cell 0), and the start of the partition.
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout triv]

omit [Kraken.WellFormedLayout triv] in
theorem beq0_32 (b : Nat) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 b == 0#32) = decide (b = 0) := by
  by_cases h : b = 0
  · subst h; rfl
  · have : BitVec.ofNat 32 b ≠ 0#32 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp at this; omega
    simp [h, this]

omit [Kraken.WellFormedLayout triv] in
theorem sw_sext (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_signExtend, hk]
  intro _; omega

omit [Kraken.WellFormedLayout triv] in
theorem sw32_64' (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

/-- Instructions 25-26: leave if `cell1 ≥ n`. -/
theorem blk_test (s : MachineData) (A : BitVec 64) (n c : Nat) (hn : n < 2 ^ 31) (hc : c < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (h64 : Mem.loadInt s.dmem (A + 64#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 24 s (Post (if n ≤ c then 120 else 27) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h64
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr8, ofInt_toNat32, setWidth_ofNat c (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hc, toInt_ofNat32 _ hn]
          by_cases h : n ≤ c
          · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

omit [Kraken.WellFormedLayout triv] in
theorem beq_sub64' (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

/-- Instructions 27-29: `cell2 = posp[cell1]`; is the cell a singleton (`cell2 = cell1`)? -/
theorem blk_posp (s : MachineData) (PP : BitVec 64) (c e : Nat) (hc : c < 2 ^ 31) (he : e < 2 ^ 31)
    (hr11 : s.regs.r11.toBitVec = PP) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hld : Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 e).toNat : Int)) :
    At 27 s (Post (if e = c then 30 else 37) { s.regs with r14 := .ofBitVec (BitVec.ofNat 64 e) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hr8]; exact kread hld
    kstep 0
    kstep 2
    tactic =>
      knorm [hr8, signExtend_ofNat e he, beq_sub64' e c (by omega) (by omega)]
      by_cases h : e = c
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 30-32: a singleton cell: `next = count[cell1]`; is `cell1 = 0`? -/
theorem blk_single (s : MachineData) (C : BitVec 64) (c : Nat) (x : BitVec 32) (hc : c < 2 ^ 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hlc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4 = some (x.toNat : Int)) :
    At 30 s (Post (if c = 0 then 34 else 33)
      { s.regs with rax := .ofBitVec (x.signExtend 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hr8]; exact kread hlc
    kstep 2
    tactic =>
      knorm [hr8, BitVec.and_self, setWidth_ofNat c hc, beq0_32 c hc, ofInt_toNat32]
      by_cases h : c = 0
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 33: `count[prev] = next`. -/
theorem blk_unlink (s : MachineData) (C : BitVec 64) (pv : Nat) (x : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 pv)
    (hrax : s.regs.rax.toBitVec = x.signExtend 64)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4).isSome) :
    At 33 s (Post 34 s.regs s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4 x.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hrsi]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hrsi, hrax, sw_sext]
      kfin

/-- Instructions 35-36: `cell1 = next`. -/
theorem blk_head (s : MachineData) :
    At 34 s (Post 24 { s.regs with r8 := s.regs.rax } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instructions 38-39: `c1 = cell1`, `c2 = cell2`. -/
theorem blk_cset (s : MachineData) :
    At 37 s (Post 40 { s.regs with rbp := s.regs.r8, r9 := s.regs.r14 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

end NautyVerified.Hybrid.TrivAsm
