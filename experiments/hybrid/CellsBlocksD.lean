import CellsBlocksC

/-!
# Blocks of `refine_cells`: the cell list

The blocks that keep clist's cell list in `count`: unlinking a singleton
(instructions 34-40), parking `next` (41-42), linking a cell that does not split
(72-74), and the relinking scan over the fragments of a cell that split
(195-214). As in `CellsBlocksA`-`CellsBlocksC`, each lemma runs one block and
states the exact machine data it ends in.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout cells]

omit [Kraken.WellFormedLayout cells] in
theorem beq0_32 (b : Nat) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 b == 0#32) = decide (b = 0) := by
  by_cases h : b = 0
  · subst h; rfl
  · have : BitVec.ofNat 32 b ≠ 0#32 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp at this; omega
    simp [h, this]

omit [Kraken.WellFormedLayout cells] in
theorem beq_sub64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

omit [Kraken.WellFormedLayout cells] in
theorem one_64 : Int64.toInt 1 = 1 := by decide

omit [Kraken.WellFormedLayout cells] in
theorem sw_sext (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_signExtend, hk]
  intro _; omega

/-- Instructions 34-35: is `cell1 = 0`? -/
theorem blk_stest (s : MachineData) (c : Nat) (hc : c < 2 ^ 32)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) :
    At 46 s (Post (if c = 0 then 50 else 48) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, BitVec.and_self, setWidth_ofNat c hc, beq0_32 c hc]
      by_cases h : c = 0
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 36-37: `count[prev] = next`. -/
theorem blk_unlink (s : MachineData) (C : BitVec 64) (pv : Nat) (x : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hz13 : s.zmms.zmm13 = vx (BitVec.ofNat 64 pv))
    (hrax : s.regs.rax.toBitVec = x.signExtend 64)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4).isSome) :
    At 48 s (Post 50 { s.regs with r9 := .ofBitVec (BitVec.ofNat 64 pv) } s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4 x.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hrbx, hz13, vx_low]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hz13, vx_low, hrax, sw_sext]
      kfin

/-- Instructions 38-40: `cell1 = next`. -/
theorem blk_head (s : MachineData) :
    At 50 s (Post 39 { s.regs with r8 := s.regs.rax } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instruction 42: park `next`. -/
theorem blk_cell (s : MachineData) :
    At 53 s (Post 55 s.regs { s.zmms with zmm14 := vx s.regs.rax.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 30-33 (`.Lsame0`): a cell that does not split keeps its link: `count[cell1] = next`,
    `prev = cell1`, `r8 = next`, `rdx = cell1`. -/
theorem blk_same0a (s : MachineData) (C X : BitVec 64) (c : Nat)
    (hrbx : s.regs.rbx.toBitVec = C) (hz7 : s.zmms.zmm7 = vx (BitVec.ofNat 64 c))
    (hz14 : s.zmms.zmm14 = vx X)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4).isSome) :
    At 29 s (Post 34 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 c), r8 := .ofBitVec X }
      { s.zmms with zmm13 := vx (BitVec.ofNat 64 c) }
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4 (X.setWidth 32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hrbx, hz7, vx_low]; exact hm
    kstep 1
    tactic =>
      knorm [hrbx, hz7, hz14, vx_low]
      kfin

/-- Instructions 208-213: `rsi = posp = bucket + (n + 2)`; `count[cell1] = next`, `prev = c1 = cell1`. -/
theorem blk_fixed (s : MachineData) (A B C X : BitVec 64) (n c : Nat) (hn : n < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hr15 : s.regs.r15.toBitVec = B) (hrbx : s.regs.rbx.toBitVec = C)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 c) (hz14 : s.zmms.zmm14 = vx X)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4).isSome) :
    At 445 s (Post 452
      { s.regs with
          rsi := .ofBitVec (B + BitVec.ofNat 64 (4 * (n + 2))), rax := .ofBitVec X,
          r12 := .ofBitVec (BitVec.ofNat 64 c), r8 := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4 (X.setWidth 32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h80
    kstep 1
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hrbx, hr14]; exact hm
    kstep 2
    tactic =>
      knorm [hr15, hrbx, hr14, hz14, vx_low, ofInt_toNat, ofInt_toNat32, BitVec.ofInt_natCast,
        signExtend_ofNat n hn, lea_posp]
      kfin

/-- Instruction 215: the end `c2 = posp[c1]` of the fragment at `c1`. -/
theorem blk_subload (s : MachineData) (PP : BitVec 64) (c1 : Nat) (p : BitVec 32)
    (hrsi : s.regs.rsi.toBitVec = PP) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hld : Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * c1)) 4 = some (p.toNat : Int)) :
    At 452 s (Post 454 { s.regs with rcx := .ofBitVec (p.signExtend 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr8]; exact kread hld
    kstep 0
    tactic =>
      knorm []
      kfin

/-- Instructions 216-217: a fragment of one vertex? -/
theorem blk_subt1 (s : MachineData) (c1 c2 : Nat) (h1 : c1 < 2 ^ 64) (h2 : c2 < 2 ^ 64)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c2) :
    At 454 s (Post (if c1 = c2 then 461 else 456) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, hrcx]
      rw [beq_sub64 _ _ h1 h2]
      by_cases h : c1 = c2
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 218-219: the first fragment? -/
theorem blk_subt2 (s : MachineData) (c1 cell1 : Nat) (h1 : c1 < 2 ^ 64) (h2 : cell1 < 2 ^ 64)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 cell1) :
    At 456 s (Post (if c1 = cell1 then 461 else 458) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, hr14]
      rw [beq_sub64 _ _ h1 h2]
      by_cases h : c1 = cell1
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 220: `count[c1] = next`. -/
theorem blk_link1 (s : MachineData) (C X : BitVec 64) (c1 : Nat)
    (hrbx : s.regs.rbx.toBitVec = C) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hrax : s.regs.rax.toBitVec = X)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c1)) 4).isSome) :
    At 458 s (Post 459 s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * c1)) 4 (X.setWidth 32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hr8, hrax]
      kfin

/-- Instructions 221-222: `count[prev] = c1`, `prev = c1`. -/
theorem blk_link2 (s : MachineData) (C : BitVec 64) (c1 pv : Nat) (hc1 : c1 < 2 ^ 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 pv)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4).isSome) :
    At 459 s (Post 461 { s.regs with r12 := .ofBitVec (BitVec.ofNat 64 c1) } s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4 (BitVec.ofNat 32 c1).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr12]; exact hm
    kstep 1
    tactic =>
      knorm [hrbx, hr8, hr12, setWidth_ofNat c1 hc1]
      kfin

/-- Instructions 224-226: `c1 = c2 + 1`; another fragment? -/
theorem blk_subnext (s : MachineData) (c2 j : Nat) (hc : c2 + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c2) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 461 s (Post (if c2 + 1 ≤ j then 452 else 465)
      { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (c2 + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 c2 + 1#64 = BitVec.ofNat 64 (c2 + 1) := by rw [BitVec.ofNat_add]
  sym =>
    kstep 3
    tactic =>
      knorm [hrcx, hr9, one_64, e]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ hc, toInt_ofNat64 _ hj]
      by_cases h : c2 + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All,
          Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All,
          Bool.false_eq_true]
        kfin

end NautyVerified.Hybrid.CellsAsm
