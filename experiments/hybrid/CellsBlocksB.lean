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

omit [Kraken.WellFormedLayout cells] in
theorem lea_posp (B : BitVec 64) (n : Nat) :
    B + BitVec.ofNat 64 (4 * n) + BitVec.ofInt 64 (Int64.toInt 8) = B + BitVec.ofNat 64 (4 * (n + 2)) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 8) = BitVec.ofNat 64 8 by decide,
    show 4 * (n + 2) = 4 * n + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]

/-- Instructions 23-25: reload `n` and `bucket`; `rsi = posp = bucket + (n + 2)`. -/
theorem blk_load (s : MachineData) (A B : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (B.toNat : Int)) :
    At 22 s (Post 26
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 n), rsi := .ofBitVec (B + BitVec.ofNat 64 (4 * (n + 2))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    kstep 0
    tactic =>
      knorm [ofInt_toNat, ofInt_toNat32, BitVec.ofInt_natCast, setWidth_ofNat' n (by omega), lea_posp]
      kfin

/-- Instructions 28-29: leave if `cell1 ≥ n`. -/
theorem blk_test (s : MachineData) (n c : Nat) (hn : n < 2 ^ 31) (hc : c < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) :
    At 26 s (Post (if n ≤ c then 232 else 29) s.regs s.zmms s.dmem s.df) := by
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

omit [Kraken.WellFormedLayout cells] in
theorem beq_sub (a b : BitVec 64) : (a - b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : a - b ≠ 0#64 := fun e => h (by bv_omega)
    simp [h, this]

/-- Instructions 30-33: `next = count[cell1]`, `cell2 = posp[cell1]`; is `cell2 ≠ cell1`? -/
theorem blk_posp (s : MachineData) (C PP : BitVec 64) (c : Nat) (p x : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = C)
    (hrsi : s.regs.rsi.toBitVec = PP) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hlc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4 = some (x.toNat : Int))
    (hld : Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4 = some (p.toNat : Int)) :
    At 29 s (Post (if p.signExtend 64 = BitVec.ofNat 64 c then 33 else 40)
      { s.regs with rax := .ofBitVec (x.signExtend 64), r9 := .ofBitVec (p.signExtend 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hr8]; exact kread hlc
    kstep 1
    case hread => tactic => knorm [hrsi, hr8]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr8]
      rw [beq_sub]
      by_cases h : p.signExtend 64 = BitVec.ofNat 64 c
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.not_false]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 43-45: `bmin = n + 1`, `bmax = 0`; jump to `.Lpick` (instruction 262). -/
theorem blk_mset (s : MachineData) (n : Nat) (hn : n + 1 < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) :
    At 42 s (Post 294
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (n + 1)), rsi := .ofBitVec 0#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrcx, setWidth_ofNat n (by omega), BitVec.xor_self, BitVec.setWidth_zero]
      refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
      simp only [Reg64s.mk.injEq, true_and, and_true]
      apply uint64_ext; simp only [UInt64.toBitVec_ofBitVec]
      apply BitVec.eq_of_toNat_eq; simp; omega

/-- Instructions 47-51: the row of member `i`. -/
theorem blk_row (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32) (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 45 s (Post 51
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

end NautyVerified.Hybrid.CellsAsm
