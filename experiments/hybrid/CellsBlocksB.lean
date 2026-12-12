import CellsStep

/-!
# Blocks of `refine_cells`: the cell search
-/

namespace NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000

variable [Kraken.WellFormedLayout cells]

omit [Kraken.WellFormedLayout cells] in
theorem ofInt_emod32 (x : Int) : BitVec.ofInt 32 (x % 2 ^ 32) = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt, Int.emod_emod_of_dvd]

/-- Instructions 24-29: reload `n`, `ptn` and `level`; leave if `cell1 ≥ n`. -/
theorem blk_reload (s : MachineData) (A ptn : BitVec 64) (n c : Nat) (lv : BitVec 32)
    (hn : n < 2 ^ 31) (hc : c < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ptn.toNat : Int))
    (h72 : Mem.loadInt s.dmem (A + 72#64) 4 = some (lv.toNat : Int)) :
    At 23 s (Post (if n ≤ c then 191 else 30)
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 n), rsi := .ofBitVec ptn,
          rdx := .ofBitVec (lv.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h72
    kstep 2
    tactic =>
      knorm [hr8, ofInt_toNat, ofInt_toNat32, BitVec.ofInt_natCast, setWidth_ofNat c (by omega), setWidth_ofNat n (by omega),
        setWidth_ofNat' n (by omega)]
      rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hc, toInt_ofNat32 _ hn]
      by_cases h : n ≤ c
      · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All]
        exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- Instructions 24-26: reload `n`, `ptn` and `level`. -/
theorem blk_load (s : MachineData) (A ptn : BitVec 64) (n : Nat) (lv : BitVec 32) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ptn.toNat : Int))
    (h72 : Mem.loadInt s.dmem (A + 72#64) 4 = some (lv.toNat : Int)) :
    At 23 s (Post 27
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 n), rsi := .ofBitVec ptn,
          rdx := .ofBitVec (lv.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h72
    kstep 0
    tactic =>
      knorm [ofInt_toNat, ofInt_toNat32, BitVec.ofInt_natCast, setWidth_ofNat' n (by omega)]
      kfin

/-- Instructions 28-29: leave if `cell1 ≥ n`. -/
theorem blk_test (s : MachineData) (n c : Nat) (hn : n < 2 ^ 31) (hc : c < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) :
    At 27 s (Post (if n ≤ c then 191 else 30) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, hrcx, setWidth_ofNat c (by omega), setWidth_ofNat n (by omega)]
      rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hc, toInt_ofNat32 _ hn]
      by_cases h : n ≤ c
      · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All]
        exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Kraken.WellFormedLayout cells] in
theorem sw32_64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

omit [Kraken.WellFormedLayout cells] in
theorem beq_ofNat32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0#32) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0#32 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

omit [Kraken.WellFormedLayout cells] in
theorem beq_ofNat64 (a : Nat) (b : BitVec 64) :
    (b + 1#64 == 0#64) = decide (b + 1#64 = 0#64) := by
  by_cases h : b + 1#64 = 0#64 <;> simp [h]

/-- Instructions 30-31: is `ptn[cell1] > level`? -/
theorem blk_ptn (s : MachineData) (ptn : BitVec 64) (c : Nat) (lv p : BitVec 32)
    (hrsi : s.regs.rsi.toBitVec = ptn) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hrdx : s.regs.rdx.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (ptn + BitVec.ofNat 64 (4 * c)) 4 = some (p.toNat : Int)) :
    At 30 s (Post (if lv.toInt < p.toInt then 34 else 32) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr8]; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrdx, sw32_64]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 32-33: a singleton cell. -/
theorem blk_single (s : MachineData) (c : Nat) (hc : c + 1 < 2 ^ 64)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) :
    At 32 s (Post 27 { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (c + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8]
      kfin

/-- Instruction 35: `r9 = cell1`. -/
theorem blk_cell (s : MachineData) :
    At 35 s (Post 36 { s.regs with r9 := s.regs.r8 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 37-39: one step of the search for `cell2`. -/
theorem blk_end (s : MachineData) (ptn : BitVec 64) (j : Nat) (lv p : BitVec 32) (hj : j + 1 < 2 ^ 64)
    (hrsi : s.regs.rsi.toBitVec = ptn) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (ptn + BitVec.ofNat 64 (4 * (j + 1))) 4 = some (p.toNat : Int)) :
    At 36 s (Post (if lv.toInt < p.toInt then 36 else 40)
      { s.regs with r9 := .ofBitVec (BitVec.ofNat 64 (j + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 2
    case hread => tactic => knorm [hrsi, hr9, e, e']; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrdx, hr9, e, e', sw32_64]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

theorem blk_mset (s : MachineData) (n : Nat) (hn : n + 1 < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) :
    At 40 s (Post 43
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (n + 1)), rsi := .ofBitVec 0#64 }
      { s.zmms with zmm7 := vx s.regs.r8.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrcx, setWidth_ofNat n (by omega), BitVec.xor_self, BitVec.setWidth_zero]
      refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
      simp only [Reg64s.mk.injEq, true_and, and_true]
      apply uint64_ext; simp only [UInt64.toBitVec_ofBitVec]
      apply BitVec.eq_of_toNat_eq; simp; omega

/-- Instructions 44-48: the row of member `i`. -/
theorem blk_row (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32) (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 43 s (Post 49
      { s.regs with
          rdx := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * v))), rcx := s.regs.r14,
          rax := .ofBitVec 0#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 4
    tactic =>
      knorm [hr12, hr11, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.xor_self,
        BitVec.setWidth_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      kfin

/-- Instructions 50-55: one word of the row. -/
theorem blk_word (s : MachineData) (W R x a b : BitVec 64) (acc : Nat) (hacc : acc < 2 ^ 32)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 acc)
    (hlw : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlg : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int)) :
    At 49 s (Post (if x + 1 = 0#64 then 56 else 49)
      { s.regs with
          rdi := .ofBitVec (a &&& b).cpop,
          rax := .ofBitVec (((a &&& b).cpop.setWidth 32 + BitVec.ofNat 32 acc).setWidth 64),
          rcx := .ofBitVec (x + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, hrcx]; exact kread hlw
    kstep 1
    case hread => tactic => knorm [hrdx, hrcx]; exact kread hlg
    kstep 4
    tactic =>
      knorm [hrax, hrcx, ofInt_toNat, setWidth_ofNat acc hacc]
      by_cases h : x + 1 = 0#64
      · rw [show (x + 1 == 0#64) = true from beq_iff_eq.mpr h]
        simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · rw [show (x + 1 == 0#64) = false from beq_eq_false_iff_ne.mpr h]
        simp only [h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

end NautyVerified.Hybrid.CellsAsm
