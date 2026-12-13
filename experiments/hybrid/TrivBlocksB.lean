import TrivBlocksA

/-!
# Blocks of `refine_trivial`: the cell walk and the cell end scan

Instructions 22-47: the loop test, a singleton cell (unlinked unless it is cell 0),
and the scan for `cell2`, two `ptn` entries per step.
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

/-- Instructions 23-24: leave if `cell1 ≥ n`. -/
theorem blk_test (s : MachineData) (A : BitVec 64) (n c : Nat) (hn : n < 2 ^ 31) (hc : c < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (h64 : Mem.loadInt s.dmem (A + 64#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 22 s (Post (if n ≤ c then 125 else 25) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 25-26: is `ptn[cell1] > level`? -/
theorem blk_ptn (s : MachineData) (ptn : BitVec 64) (c : Nat) (lv p : BitVec 32)
    (hr11 : s.regs.r11.toBitVec = ptn) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hrdx : s.regs.rdx.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (ptn + BitVec.ofNat 64 (4 * c)) 4 = some (p.toNat : Int)) :
    At 25 s (Post (if lv.toInt < p.toInt then 34 else 27) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hr8]; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrdx, sw32_64', ofInt_toNat32]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 27-29: a singleton cell: `next = count[cell1]`; is `cell1 = 0`? -/
theorem blk_single (s : MachineData) (C : BitVec 64) (c : Nat) (x : BitVec 32) (hc : c < 2 ^ 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hlc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4 = some (x.toNat : Int)) :
    At 27 s (Post (if c = 0 then 31 else 30)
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

/-- Instruction 30: `count[prev] = next`. -/
theorem blk_unlink (s : MachineData) (C : BitVec 64) (pv : Nat) (x : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 pv)
    (hrax : s.regs.rax.toBitVec = x.signExtend 64)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4).isSome) :
    At 30 s (Post 31 s.regs s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4 x.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hrsi]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hrsi, hrax, sw_sext]
      kfin

/-- Instructions 32-33: `cell1 = next`. -/
theorem blk_head (s : MachineData) :
    At 31 s (Post 22 { s.regs with r8 := s.regs.rax } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instruction 35: the scan for `cell2` starts at `cell1`. -/
theorem blk_cell (s : MachineData) :
    At 34 s (Post 36 { s.regs with r14 := s.regs.r8 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

omit [Kraken.WellFormedLayout triv] in
theorem addr4 (P : BitVec 64) (j : Nat) :
    P + BitVec.ofNat 64 (4 * j) + BitVec.ofInt 64 (4 : Int64).toInt = P + BitVec.ofNat 64 (4 * (j + 1)) := by
  rw [show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide]
  bv_omega

/-- Instructions 37-38: is `ptn[j + 1] ≤ level`? -/
theorem blk_end (s : MachineData) (ptn : BitVec 64) (j : Nat) (lv p : BitVec 32)
    (hr11 : s.regs.r11.toBitVec = ptn) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (ptn + BitVec.ofNat 64 (4 * (j + 1))) 4 = some (p.toNat : Int)) :
    At 36 s (Post (if p.toInt ≤ lv.toInt then 43 else 39) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hr14, addr4]; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrdx, sw32_64', ofInt_toNat32]
          rw [le32' _ _ _ _ rfl rfl]
          by_cases h : p.toInt ≤ lv.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 39-41: `j += 2`; is `ptn[j + 2] > level`? -/
theorem blk_end2 (s : MachineData) (ptn : BitVec 64) (j : Nat) (lv p : BitVec 32)
    (hr11 : s.regs.r11.toBitVec = ptn) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (ptn + BitVec.ofNat 64 (4 * (j + 2))) 4 = some (p.toNat : Int)) :
    At 39 s (Post (if lv.toInt < p.toInt then 36 else 42)
      { s.regs with r14 := .ofBitVec (BitVec.ofNat 64 (j + 2)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 j + 2#64 = BitVec.ofNat 64 (j + 2) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 j + 2 = BitVec.ofNat 64 (j + 2) := by rw [BitVec.ofNat_add]; rfl
  have e2 : ptn + (2#64 + BitVec.ofNat 64 j) * 4#64 = ptn + BitVec.ofNat 64 (4 * (j + 2)) := by bv_omega
  sym =>
    kstep 2
    case hread => tactic => knorm [hr11, hr14, e, e', e2]; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrdx, hr14, e, e', sw32_64', ofInt_toNat32]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instruction 42: `jmp .Lend0`. -/
theorem blk_end0 (s : MachineData) : At 42 s (Post 45 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      kfin

/-- Instruction 44: `cell2 = j + 1`. -/
theorem blk_end1 (s : MachineData) (j : Nat) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 j) :
    At 43 s (Post 45 { s.regs with r14 := .ofBitVec (BitVec.ofNat 64 (j + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 1
    tactic =>
      (try knorm [hr14, e, e'])
      kfin

/-- Instructions 46-47: `c1 = cell1`, `c2 = cell2`. -/
theorem blk_cset (s : MachineData) :
    At 45 s (Post 48 { s.regs with rbp := s.regs.r8, r9 := s.regs.r14 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

end NautyVerified.Hybrid.TrivAsm
