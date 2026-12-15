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

/-- Instructions 23-26: reload `n` and `bucket`; `rsi = posp = bucket + (n + 2)`; to `.Louter`. -/
theorem blk_load (s : MachineData) (A B : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (B.toNat : Int)) :
    At 22 s (Post 39
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 n), rsi := .ofBitVec (B + BitVec.ofNat 64 (4 * (n + 2))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 2
    tactic =>
      knorm [ofInt_toNat, ofInt_toNat32, BitVec.ofInt_natCast, setWidth_ofNat' n (by omega), lea_posp]
      kfin

/-- Instructions 40-41: leave if `cell1 ≥ n`. -/
theorem blk_test (s : MachineData) (n c : Nat) (hn : n < 2 ^ 31) (hc : c < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) :
    At 39 s (Post (if n ≤ c then 473 else 42) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 42-45: `next = count[cell1]`, `cell2 = posp[cell1]`; is `cell2 ≠ cell1`? -/
theorem blk_posp (s : MachineData) (C PP : BitVec 64) (c : Nat) (p x : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = C)
    (hrsi : s.regs.rsi.toBitVec = PP) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hlc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4 = some (x.toNat : Int))
    (hld : Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4 = some (p.toNat : Int)) :
    At 42 s (Post (if p.signExtend 64 = BitVec.ofNat 64 c then 46 else 53)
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

end NautyVerified.Hybrid.CellsAsm
