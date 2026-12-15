import BcStep

/-!
# Blocks of `bestcell_core`: entry and the starts scan

Each lemma runs one straight-line block (up to its branch) and states the exact machine
data it ends in. Instruction numbers are positions in `bcProgram` (labels count).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem sw32_64' (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem l64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb != ((a - b).toInt != x - y)) = decide (x < y) := by
  subst hx hy; exact l64 a b

theorem g64 (a b : BitVec 64) :
    (!((a - b) == 0) && ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt))) =
      decide (b.toInt < a.toInt) := by
  rw [ge64, (sub_facts64 a b).2.2.2.2]
  by_cases h : b.toInt < a.toInt
  · simp [h, Int.le_of_lt h, Int.ne_of_gt h]
  · by_cases h' : a.toInt = b.toInt <;> simp [h, h'] <;> omega

theorem g64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    (!((a - b) == 0#64) && ((a - b).msb == ((a - b).toInt != x - y))) = decide (y < x) := by
  subst hx hy; exact g64 a b

theorem sw_ofNat (i : Nat) : (BitVec.ofNat 64 i).setWidth 32 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

theorem beq0_64 (t : Nat) (ht : t < 2 ^ 64) : (BitVec.ofNat 64 t == 0#64) = decide (t = 0) := by
  by_cases h : t = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 t ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp at this; omega
    simp [h, this]

variable [Kraken.WellFormedLayout bc]

set_option maxRecDepth 20000 in
/-- Instructions 27-41: park the callee-saved registers and the struct pointer, load `ptn`,
    `workperm`, `level`, `n`; `i = nnt = 0`; `0 < n`. -/
theorem blk_entry (s : MachineData) (A pt wp : BitVec 64) (lv : BitVec 32) (n : Nat)
    (hn : n < 2 ^ 31) (hn0 : 0 < n) (hA : s.regs.rdi.toBitVec = A)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (pt.toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (wp.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 4 = some (lv.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 27 s (Post 42
      { s.regs with
          rax := .ofBitVec 0, rcx := .ofBitVec (BitVec.ofNat 64 n), rdx := .ofBitVec (lv.setWidth 64),
          rsi := .ofBitVec pt, r9 := .ofBitVec 0, r11 := .ofBitVec wp }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec,
          zmm4 := vx s.regs.r14.toBitVec, zmm5 := vx s.regs.r15.toBitVec,
          zmm6 := vx A }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 8
    case hread => tactic => knorm [hA]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h24
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h48
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 4
    tactic =>
      knorm [hA, ofInt_toNat, ofInt_toNat32, signExtend_ofNat n hn, BitVec.xor_self, BitVec.setWidth_zero]
      rw [ge64, toInt_ofNat64 n (by omega)]
      simp only [show decide ((n : Int) ≤ (0#64).toInt) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All]
      kfin


/-- Instructions 43-44: `ptn[i] > level`? -/
theorem blk_scan (s : MachineData) (PT : BitVec 64) (lv x : BitVec 32) (i : Nat)
    (hrsi : s.regs.rsi.toBitVec = PT) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * i)) 4 = some (x.toNat : Int)) :
    At 42 s (Post (if lv.toInt < x.toInt then 50 else 45) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrax]; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrdx, ofInt_toNat32, sw32_64']
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin


/-- Instructions 46-48: `++i`; continue the scan if `i < n`. -/
theorem blk_snext (s : MachineData) (i n : Nat) (hi : i + 1 < 2 ^ 62) (hn : n < 2 ^ 62)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) :
    At 45 s (Post (if i + 1 < n then 42 else 49) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, hrcx, e, e']
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i + 1 < n
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 49: `jmp .Lscanned`. -/
theorem blk_j23 (s : MachineData) : At 49 s (Post 58 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 51-52: `workperm[nnt++] = i`. -/
theorem blk_start (s : MachineData) (WP : BitVec 64) (i t : Nat) (ht : t + 1 < 2 ^ 64)
    (hr11 : s.regs.r11.toBitVec = WP) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 t)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * t)) 4).isSome) :
    At 50 s (Post 53 { s.regs with r9 := .ofBitVec (BitVec.ofNat 64 (t + 1)) } s.zmms
      (Mem.storeInt s.dmem (WP + BitVec.ofNat 64 (4 * t)) 4 (BitVec.ofNat 32 i).toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr11, hr9]; exact hm
    kstep 1
    tactic =>
      knorm [hr11, hr9, hrax, e, e', sw_ofNat]
      kfin

/-- Instructions 54-56: `++i`; skip on while `ptn[i] > level`. -/
theorem blk_skip (s : MachineData) (PT : BitVec 64) (lv x : BitVec 32) (i : Nat) (hi : i + 1 < 2 ^ 62)
    (hrsi : s.regs.rsi.toBitVec = PT) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * (i + 1))) 4 = some (x.toNat : Int)) :
    At 53 s (Post (if lv.toInt < x.toInt then 53 else 57) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hrsi, hrax, e, e']; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrdx, hrax, e, e', ofInt_toNat32, sw32_64']
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instruction 57: `jmp .Lsnext`. -/
theorem blk_j31 (s : MachineData) : At 57 s (Post 45 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 59-60: no nonsingleton cell if `nnt = 0`. -/
theorem blk_scanned (s : MachineData) (t : Nat) (ht : t < 2 ^ 64)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 t) :
    At 58 s (Post (if t = 0 then 61 else 63) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr9, BitVec.and_self, beq0_64 t ht]
      by_cases h : t = 0
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 61-62: return `n`. -/
theorem blk_retn (s : MachineData) : At 61 s (Post 462 { s.regs with rax := s.regs.rcx } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instructions 463-469: restore the callee-saved registers and return. -/
theorem blk_ret (s : MachineData) (b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64)
    (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4)
    (hz5 : s.zmms.zmm5 = vx b5)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 462 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rbx := .ofBitVec b0, rbp := .ofBitVec b1, r12 := .ofBitVec b2,
            r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 7
    tactic =>
      knorm [hz0, hz1, hz2, hz3, hz4, hz5, vx_low]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.BcAsm
