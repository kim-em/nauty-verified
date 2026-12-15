import CellsBlocksB

/-!
# Blocks of `refine_cells`: after the member loop

The straight-line blocks from the end of the member loop to the return. Each
lemma runs one block (up to its branch) from the given instruction index and
states the exact machine data it ends in, as in `CellsBlocksA`/`CellsBlocksB`.
Instruction indices are positions in `cellsProgram` (labels included).
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout cells]

omit [Kraken.WellFormedLayout cells] in
private theorem i64_one : Int64.toInt 1 = 1 := by decide

omit [Kraken.WellFormedLayout cells] in
private theorem succ32 (i : Nat) : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

omit [Kraken.WellFormedLayout cells] in
private theorem succ32' (i : Nat) (h : i < 2 ^ 64) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 i).toNat + 1) = BitVec.ofNat 32 (i + 1) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Kraken.WellFormedLayout cells] in
private theorem beq0 (b : Nat) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 b == 0#32) = decide (b = 0) := by
  by_cases h : b = 0
  · subst h; rfl
  · have : BitVec.ofNat 32 b ≠ 0#32 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp at this; omega
    simp [h, this]

omit [Kraken.WellFormedLayout cells] in
private theorem succ64'' (i : Nat) (h : i < 2 ^ 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 i).toNat + 1) = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Kraken.WellFormedLayout cells] in
private theorem addr_m4 (P : BitVec 64) (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 31) :
    P + BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c)) * 4#64 + BitVec.ofInt 64 (-4 : Int64).toInt =
      P + BitVec.ofNat 64 (4 * (c - 1)) := by
  rw [setWidth_ofNat c (by omega), signExtend_ofNat c h2,
    show BitVec.ofInt 64 (-4 : Int64).toInt = 0#64 - 4#64 by decide]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

omit [Kraken.WellFormedLayout cells] in
private theorem addr_m4' (P : BitVec 64) (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 31) :
    P + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (-4 : Int64).toInt = P + BitVec.ofNat 64 (4 * (c - 1)) := by
  rw [show BitVec.ofInt 64 (-4 : Int64).toInt = 0#64 - 4#64 by decide]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

omit [Kraken.WellFormedLayout cells] in
private theorem min_sel (lo cn : Nat) (hlo : lo < 2 ^ 32) (hcn : cn < 2 ^ 32) :
    BitVec.setWidth 64 (if decide (cn < lo) = true then BitVec.ofNat 32 cn else BitVec.ofNat 32 lo) =
      BitVec.ofNat 64 (min lo cn) := by
  by_cases h : cn < lo
  · simp only [h, decide_true, ↓reduceIte, setWidth_ofNat' cn hcn, Nat.min_eq_right (Nat.le_of_lt h)]
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, setWidth_ofNat' lo hlo,
      Nat.min_eq_left (Nat.le_of_not_lt h)]

omit [Kraken.WellFormedLayout cells] in
private theorem max_sel (hi cn : Nat) (hhi : hi < 2 ^ 32) (hcn : cn < 2 ^ 32) :
    BitVec.setWidth 64 (if decide (hi < cn) = true then BitVec.ofNat 32 cn else BitVec.ofNat 32 hi) =
      BitVec.ofNat 64 (max hi cn) := by
  by_cases h : hi < cn
  · simp only [h, decide_true, ↓reduceIte, setWidth_ofNat' cn hcn, Nat.max_eq_right (Nat.le_of_lt h)]
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, setWidth_ofNat' hi hhi,
      Nat.max_eq_left (Nat.le_of_not_lt h)]

omit [Kraken.WellFormedLayout cells] in
private theorem lea_s (a b : Nat) (h : a + b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a + BitVec.ofNat 64 (1 * b))) =
      BitVec.ofNat 64 (a + b) := by
  rw [Nat.one_mul, ← BitVec.ofNat_add, setWidth_ofNat _ (by omega), signExtend_ofNat _ h]

omit [Kraken.WellFormedLayout cells] in
private theorem lea_z (a b : Nat) (h : a + b < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a + BitVec.ofNat 64 (1 * b))) =
      BitVec.ofNat 64 (a + b) := by
  rw [Nat.one_mul, ← BitVec.ofNat_add, setWidth_ofNat _ h, setWidth_ofNat' _ h]

omit [Kraken.WellFormedLayout cells] in
private theorem cnt_eq (c : Nat) :
    (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 c))).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 32)]

omit [Kraken.WellFormedLayout cells] in
private theorem sar6 (c : Nat) (hc : c < 2 ^ 31) :
    BitVec.signExtend 64 ((BitVec.ofNat 32 c).sshiftRight 6) = BitVec.ofNat 64 (c / 64) := by
  have : (BitVec.ofNat 32 c).sshiftRight 6 = BitVec.ofNat 32 (c / 64) := by
    rw [BitVec.sshiftRight_eq_of_msb_false]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [this, signExtend_ofNat _ (by omega)]

omit [Kraken.WellFormedLayout cells] in
private theorem bit_eq (c : Nat) : bit c = (9223372036854775808#64).ushiftRight (c % 64) := rfl

omit [Kraken.WellFormedLayout cells] in
private theorem bit_eq0 (c : Nat) (h : c % 64 = 0) : bit c = 9223372036854775808#64 := by
  rw [bit_eq, h]; rfl

omit [Kraken.WellFormedLayout cells] in
private theorem nbit_eq0 (c : Nat) (h : c % 64 = 0) : 9223372036854775807#64 = ~~~bit c := by
  rw [bit_eq0 c h]; rfl

omit [Kraken.WellFormedLayout cells] in
private theorem succ64 (i : Nat) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

omit [Kraken.WellFormedLayout cells] in
private theorem succ64' (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]

omit [Kraken.WellFormedLayout cells] in
private theorem add_sext (a b : Nat) (h : a + b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.ofNat 64 a) + BitVec.setWidth 32 (BitVec.ofNat 64 b)))) =
      BitVec.ofNat 64 (a + b) := by
  rw [setWidth_ofNat a (by omega), setWidth_ofNat b (by omega), ← BitVec.ofNat_add, sw32_64,
    signExtend_ofNat _ h]

omit [Kraken.WellFormedLayout cells] in
private theorem mash_bv (L x : Nat) (hL : L < 2 ^ 63) (hx : x < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x + (BitVec.ofNat 64 L ^^^ 27421#64)) &&& 32767#32) =
      BitVec.ofNat 64 (mash L x) := by
  apply BitVec.eq_of_toNat_eq
  have hxor : L ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat,
    mash, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 27421 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 32767 < 2 ^ 32 by omega)]
  rw [show 32767 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 32), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 64),
    Nat.add_comm x]

/-- Instructions 71-78: store `count[i]`, update `bmin`/`bmax`, next member. -/
theorem blk_cnt (s : MachineData) (C : BitVec 64) (cn i lo hi j : Nat) (hcn : cn < 2 ^ 31)
    (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 69 s (Post (if i + 1 ≤ j then 45 else 78)
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (min lo cn)), rsi := .ofBitVec (BitVec.ofNat 64 (max hi cn)),
          r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 7
    tactic =>
      knorm [hrbx, hr8, hrax, hrbp, hrsi, hr9, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega),
        setWidth_ofNat hi (by omega), succ64, succ64'' i (by omega)]
      rw [g32' _ _ _ _ rfl rfl, l32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hcn, toInt_ofNat32 _ hlo, toInt_ofNat32 _ hhi]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      simp only [Int.ofNat_lt]
      rw [min_sel lo cn (by omega) (by omega), max_sel hi cn (by omega) (by omega)]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 80-83: restore the struct pointer and `cell1`; does the cell split? -/
theorem blk_mdone (s : MachineData) (A : BitVec 64) (c lo hi : Nat) (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31)
    (hz6 : s.zmms.zmm6 = vx A) (hz7 : s.zmms.zmm7 = vx (BitVec.ofNat 64 c))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) :
    At 78 s (Post (if lo = hi then 83 else 92)
      { s.regs with
          rdi := .ofBitVec A, rcx := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm [hz6, hz7, vx_low, hrbp, hrsi, setWidth_ofNat lo (by omega), setWidth_ofNat hi (by omega)]
      rw [beq_ofNat32 _ _ (by omega) (by omega)]
      by_cases h : lo = hi
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 87-92: a cell that does not split: `longcode = MASH(longcode, bmin + cell1)`
    in `r15`. -/
theorem blk_mash (s : MachineData) (c lo L : Nat) (hc : c + lo < 2 ^ 31) (hL : L < 2 ^ 63)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 L) :
    At 86 s (Post 22
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (c + lo)), r15 := .ofBitVec (BitVec.ofNat 64 (mash L (lo + c))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 6
    tactic =>
      knorm [hrcx, hrbp, hr15, add_sext lo c (by omega), mash_bv L (lo + c) hL (by omega)]
      kfin

/-- Instructions 93-100: park four loop registers; `longcode` to `r13`, `bucket` to `r15`;
    `r14 = cell1`, `eax = bmin`. -/
theorem blk_split (s : MachineData) (A B : BitVec 64) (lo : Nat) (hlo : lo < 2 ^ 32)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) (hrdi : s.regs.rdi.toBitVec = A)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (B.toNat : Int)) :
    At 92 s (Post 101
      { s.regs with
          r13 := s.regs.r15, r15 := .ofBitVec B, r14 := s.regs.rcx, rax := .ofBitVec (BitVec.ofNat 64 lo) }
      { s.zmms with
          zmm8 := vx s.regs.r11.toBitVec, zmm9 := vx s.regs.r12.toBitVec,
          zmm10 := vx s.regs.r13.toBitVec, zmm11 := vx s.regs.r14.toBitVec }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 6
    case hread => tactic => knorm [hrdi]; exact kread h56
    kstep 2
    tactic =>
      knorm [hrbp, ofInt_toNat, setWidth_ofNat lo hlo, setWidth_ofNat' lo hlo]
      kfin

/-- Instructions 103-106: `bucket[i] = 0`. -/
theorem blk_zero (s : MachineData) (B : BitVec 64) (i hi : Nat) (hi1 : i + 1 < 2 ^ 31) (hhi : hi < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi)
    (hr15 : s.regs.r15.toBitVec = B)
    (hm : (Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 101 s (Post (if i + 1 ≤ hi then 101 else 106)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * i)) 4 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr15, hrax]; exact hm
    kstep 3
    tactic =>
      knorm [hr15, hrax, hrsi, setWidth_ofNat i (by omega), succ32, succ32' i (by omega), setWidth_ofNat' (i + 1) (by omega),
        setWidth_ofNat (i + 1) (by omega), setWidth_ofNat hi (by omega)]
      rw [le32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hi1, toInt_ofNat32 _ hhi]
      by_cases h : i + 1 ≤ hi
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 107. -/
theorem blk_fset (s : MachineData) :
    At 106 s (Post 107 { s.regs with rax := s.regs.r14 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 109-113: `++bucket[count[i]]`. -/
theorem blk_fill (s : MachineData) (C B : BitVec 64) (i b j : Nat) (x : BitVec 32) (hb : b < 2 ^ 31)
    (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = C) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr15 : s.regs.r15.toBitVec = B) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 b).toNat : Int))
    (hx : Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * b)) 4 = some (x.toNat : Int)) :
    At 107 s (Post (if i + 1 ≤ j then 107 else 113)
      { s.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 b), rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * b)) 4 (x + 1).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hrax]; exact kread hc
    kstep 1
    case hread => tactic => knorm [hr15, hrax, signExtend_ofNat b hb]; exact kread hx
    kstep 0
    case mapped => tactic => knorm [hr15, hrax, signExtend_ofNat b hb]; rw [hx]; rfl
    kstep 3
    tactic =>
      knorm [hr15, hrax, hr9, succ64, succ64'' i (by omega), signExtend_ofNat b hb,
        toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      rw [le64' _ _ _ _ (toInt_ofNat64 _ hi1) (toInt_ofNat64 _ hj)]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 114-115: `c1 = cell1`, `maxcell = -1`. -/
theorem blk_gset (s : MachineData) (c1 : Nat) (hc1 : c1 < 2 ^ 32)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 c1) :
    At 113 s (Post 115
      { s.regs with
          r8 := .ofBitVec (BitVec.ofNat 64 c1), r12 := .ofBitVec (BitVec.ofNat 64 4294967295) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr14, setWidth_ofNat c1 hc1, setWidth_ofNat' c1 hc1]
      kfin

/-- Instructions 118-120: load `bucket[i]`; skip an empty group. -/
theorem blk_gload (s : MachineData) (B : BitVec 64) (i b : Nat) (hb : b < 2 ^ 32)
    (hr15 : s.regs.r15.toBitVec = B) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i)
    (hx : Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 b).toNat : Int)) :
    At 115 s (Post (if b = 0 then 161 else 119)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 b) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr15, hrbp]; exact kread hx
    kstep 2
    tactic =>
      knorm [BitVec.and_self, setWidth_ofNat' b hb, setWidth_ofNat b hb, sw32_64, beq0 b hb]
      by_cases h : b = 0
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 164-166: next bucket index. -/
theorem blk_gnext (s : MachineData) (i hi : Nat) (hi1 : i + 1 < 2 ^ 31) (hhi : hi < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) :
    At 161 s (Post (if i + 1 ≤ hi then 115 else 165)
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrbp, hrsi, setWidth_ofNat i (by omega), setWidth_ofNat hi (by omega), succ32, sw32_64,
        succ32' i (by omega), setWidth_ofNat' (i + 1) (by omega), setWidth_ofNat (i + 1) (by omega)]
      rw [le32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hi1, toInt_ofNat32 _ hhi]
      by_cases h : i + 1 ≤ hi
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 121-129: a nonempty group: `c2`, `bucket[i] = c1`, `longcode`; is it the largest? -/
theorem blk_gstep1 (s : MachineData) (B : BitVec 64) (c1 b i L : Nat) (mc : BitVec 32)
    (h1 : c1 + b < 2 ^ 31) (h2 : i + c1 < 2 ^ 31) (hL : L < 2 ^ 63)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 b)
    (hr15 : s.regs.r15.toBitVec = B) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 L) (hr12 : s.regs.r12.toBitVec = mc.setWidth 64)
    (hm : (Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 119 s (Post (if (b : Int) ≤ mc.toInt then 130 else 128)
      { s.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 (c1 + b)), rcx := .ofBitVec (BitVec.ofNat 64 (i + c1)),
          r13 := .ofBitVec (BitVec.ofNat 64 (mash L (i + c1))) }
      s.zmms (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 c1).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hr15, hrbp]; exact hm
    kstep 7
    tactic =>
      knorm [hr8, hrax, hr15, hrbp, hr13, hr12, sw32_64, setWidth_ofNat c1 (by omega), setWidth_ofNat b (by omega),
        setWidth_ofNat i (by omega), lea_s i c1 h2, lea_z c1 b (by omega), mash_bv L (i + c1) hL h2]
      rw [le32' _ _ _ _ rfl rfl, toInt_ofNat32 b (by omega)]
      by_cases h : (b : Int) ≤ mc.toInt
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 130-131: a new largest group: `maxcell`, `maxpos = c1`. -/
theorem blk_gmax (s : MachineData) (A : BitVec 64) (c1 b : Nat) (hc1 : c1 < 2 ^ 32) (hb : b < 2 ^ 32)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 b) (hrdi : s.regs.rdi.toBitVec = A)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hm : (Mem.loadInt s.dmem (A + 96#64) 4).isSome) :
    At 128 s (Post 130 { s.regs with r12 := .ofBitVec (BitVec.ofNat 64 b) }
      s.zmms (Mem.storeInt s.dmem (A + 96#64) 4 (BitVec.ofNat 32 c1).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    tactic =>
      knorm [hrax, hr8, hrdi, setWidth_ofNat b hb, setWidth_ofNat' b hb, setWidth_ofNat c1 hc1]
      kfin

/-- Instructions 133-134: the first group of the cell? -/
theorem blk_gfirst (s : MachineData) (cell1 c1 : Nat) (h1 : cell1 < 2 ^ 32) (h2 : c1 < 2 ^ 32)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 cell1) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1) :
    At 130 s (Post (if c1 = cell1 then 148 else 133) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr14, hr8, setWidth_ofNat c1 h2, setWidth_ofNat cell1 h1]
      rw [beq_ofNat32 _ _ h2 h1]
      by_cases h : c1 = cell1
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 135-136: a singleton group? -/
theorem blk_gone (s : MachineData) (b : Nat) (hb : b < 2 ^ 32)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 b) :
    At 133 s (Post (if b = 1 then 135 else 136) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, setWidth_ofNat b hb]
      rw [beq_ofNat32 b 1 hb (by decide)]
      by_cases h : b = 1
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 137: `hint = c1`. -/
theorem blk_ghint (s : MachineData) (A : BitVec 64) (c1 : Nat) (hc1 : c1 < 2 ^ 32)
    (hrdi : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hm : (Mem.loadInt s.dmem (A + 92#64) 4).isSome) :
    At 135 s (Post 136 s.regs s.zmms (Mem.storeInt s.dmem (A + 92#64) 4 (BitVec.ofNat 32 c1).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrdi, hr8, setWidth_ofNat c1 hc1]
      kfin

/-- Instructions 139-149: `++*numcells`, `ADDELEMENT(active, c1)`. -/
theorem blk_gwide (s : MachineData) (A NC ACT w : BitVec 64) (c1 : Nat) (y : BitVec 32) (hc1 : c1 < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (hy : Mem.loadInt s.dmem NC 4 = some (y.toNat : Int))
    (h40 : Mem.loadInt (Mem.storeInt s.dmem NC 4 (y + 1).toInt) (A + 40#64) 8 = some (ACT.toNat : Int))
    (hw : Mem.loadInt (Mem.storeInt s.dmem NC 4 (y + 1).toInt) (ACT + BitVec.ofNat 64 (8 * (c1 / 64))) 8 =
      some (w.toNat : Int)) :
    At 136 s (Post 148
      { s.regs with
          rax := .ofBitVec (bit c1), r11 := .ofBitVec (ACT + BitVec.ofNat 64 (8 * (c1 / 64))),
          rcx := .ofBitVec (BitVec.ofNat 64 c1) }
      s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem NC 4 (y + 1).toInt) (ACT + BitVec.ofNat 64 (8 * (c1 / 64))) 8
        (w ||| bit c1).toInt) s.df) := by
  unfold At
  have hlt : c1 % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h24
    kstep 1
    case hread => tactic => knorm [ofInt_toNat]; exact kread hy
    kstep 0
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h40
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro af
      sym =>
        kstep 5
        tactic =>
          knorm [hr8, setWidth_ofNat c1 (by omega), cnt_eq c1, sw32_64, sar6 c1 hc1]
          by_cases h0 : c1 % 64 = 0
          · simp only [h0, Nat.reduceBEq, ↓reduceIte]
            sym =>
              kstep 1
              case hread => tactic => knorm []; exact kread hw
              kstep 0
              tactic =>
                knorm [setWidth_ofNat' c1 (by omega), ← bit_eq0 c1 h0]
                kfin
          · simp only [show (c1 % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
            sym =>
              kstep 0
              tactic =>
                simp only [hlt, ↓reduceIte]
                by_cases h1 : c1 % 64 = 1
                · simp only [show (c1 % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
                  sym =>
                    kstep 1
                    case hread => tactic => knorm []; exact kread hw
                    kstep 0
                    tactic =>
                      knorm [setWidth_ofNat' c1 (by omega), ← bit_eq c1]
                      kfin
                · simp only [show (c1 % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
                  sym =>
                    kstep 1
                    case hread => tactic => knorm []; exact kread hw
                    kstep 0
                    tactic =>
                      knorm [setWidth_ofNat' c1 (by omega), ← bit_eq c1]
                      kfin

/-- Instructions 151-152: does the group end inside the cell (`c2 ≤ cell2`)? -/
theorem blk_gptn (s : MachineData) (c2 cell2 : Nat) (h1 : c2 < 2 ^ 31) (h2 : cell2 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c2) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 cell2) :
    At 148 s (Post (if cell2 < c2 then 155 else 151) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrdx, hr9, setWidth_ofNat c2 (by omega), setWidth_ofNat cell2 (by omega)]
      rw [g32' _ _ _ _ rfl rfl, toInt_ofNat32 _ h1, toInt_ofNat32 _ h2]
      by_cases h : cell2 < c2
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 153-156: `ptn[c2 - 1] = level`. -/
theorem blk_gptnw (s : MachineData) (A PT : BitVec 64) (lv : BitVec 32) (c2 : Nat) (h1 : 1 ≤ c2)
    (h2 : c2 < 2 ^ 31) (hrdi : s.regs.rdi.toBitVec = A) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (PT.toNat : Int))
    (h72 : Mem.loadInt s.dmem (A + 72#64) 4 = some (lv.toNat : Int))
    (hm : (Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * (c2 - 1))) 4).isSome) :
    At 151 s (Post 155
      { s.regs with
          r11 := .ofBitVec PT, rax := .ofBitVec (lv.setWidth 64), rcx := .ofBitVec (BitVec.ofNat 64 c2) }
      s.zmms (Mem.storeInt s.dmem (PT + BitVec.ofNat 64 (4 * (c2 - 1))) 4 lv.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h72
    kstep 2
    case mapped => tactic =>
      knorm [hrdx, addr_m4 _ _ h1 h2]
      exact hm
    kstep 0
    tactic =>
      knorm [hrdx, sw32_64, setWidth_ofNat c2 (by omega), signExtend_ofNat c2 h2, addr_m4' _ _ h1 h2]
      kfin

omit [Kraken.WellFormedLayout cells] in
theorem lea_m1 (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.ofNat 64 c + BitVec.ofInt 64 (Int64.toInt (-1))) = BitVec.ofNat 32 (c - 1) := by
  rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = 0#64 - 1#64 by decide]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

/-- Instructions 158-162: `posp[c1] = c2 - 1`, recomputing `posp = bucket + (n + 2)`; `c1 = c2`. -/
theorem blk_gpos (s : MachineData) (A B : BitVec 64) (n c1 c2 : Nat) (hn : n < 2 ^ 31) (h1 : 1 ≤ c2)
    (h : c2 < 2 ^ 31) (hc1 : c1 < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hr15 : s.regs.r15.toBitVec = B)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (hm : (Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * (n + 2)) + BitVec.ofNat 64 (4 * c1)) 4).isSome) :
    At 155 s (Post 161
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (c2 - 1)), r11 := .ofBitVec (B + BitVec.ofNat 64 (4 * (n + 2))),
          r8 := .ofBitVec (BitVec.ofNat 64 c2) } s.zmms
      (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * (n + 2)) + BitVec.ofNat 64 (4 * c1)) 4
        (BitVec.ofNat 32 (c2 - 1)).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h80
    kstep 2
    tactic =>
      knorm [hr15, hrdx, BitVec.ofInt_natCast, signExtend_ofNat n hn, lea_posp, lea_m1 c2 h1 h,
        setWidth_ofNat' (c2 - 1) (by omega)]
      sym =>
        kstep 1
        case mapped => tactic => knorm [hr8]; exact hm
        kstep 1
        tactic =>
          knorm [hr8, hrdx, setWidth_ofNat c2 (by omega), setWidth_ofNat' c2 (by omega),
            setWidth_ofNat (c2 - 1) (by omega)]
          kfin

/-- Instructions 166-167: load `workperm`, `rax = cell1`. -/
theorem blk_gtail (s : MachineData) (A WP : BitVec 64)
    (hrdi : s.regs.rdi.toBitVec = A) (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (WP.toNat : Int)) :
    At 165 s (Post 167
      { s.regs with r11 := .ofBitVec WP, rax := s.regs.r14 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h64
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 171-179: `workperm[bucket[count[i]]++] = lab[i]`. -/
theorem blk_place (s : MachineData) (C B LAB WP : BitVec 64) (i b p j : Nat) (v : BitVec 32)
    (hb : b < 2 ^ 31) (hp : p + 1 < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = C) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr15 : s.regs.r15.toBitVec = B) (hr10 : s.regs.r10.toBitVec = LAB)
    (hr11 : s.regs.r11.toBitVec = WP) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 b).toNat : Int))
    (hbk : Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * b)) 4 = some ((BitVec.ofNat 32 p).toNat : Int))
    (hv : Mem.loadInt (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * b)) 4 (BitVec.ofNat 32 (p + 1)).toInt)
      (LAB + BitVec.ofNat 64 (4 * i)) 4 = some (v.toNat : Int))
    (hm : (Mem.loadInt (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * b)) 4 (BitVec.ofNat 32 (p + 1)).toInt)
      (WP + BitVec.ofNat 64 (4 * p)) 4).isSome) :
    At 167 s (Post (if i + 1 ≤ j then 167 else 177)
      { s.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 b), rcx := .ofBitVec (BitVec.ofNat 64 p),
          r8 := .ofBitVec (v.setWidth 64), rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * b)) 4 (BitVec.ofNat 32 (p + 1)).toInt)
        (WP + BitVec.ofNat 64 (4 * p)) 4 v.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hrax]; exact kread hc
    kstep 1
    case hread => tactic => knorm [hr15, signExtend_ofNat b hb]; exact kread hbk
    kstep 2
    case mapped => tactic =>
      knorm [hr15, signExtend_ofNat b hb]
      rw [hbk]; rfl
    kstep 0
    kstep 1
    case hread => tactic =>
      knorm [hr10, hrax, hr15, signExtend_ofNat b hb, signExtend_ofNat p (by omega), succ64,
        i64_one, succ64', sw32_64, setWidth_ofNat (p + 1) (by omega), setWidth_ofNat' (p + 1) (by omega)]
      exact kread hv
    kstep 1
    case mapped => tactic =>
      knorm [hr11, hr15, signExtend_ofNat b hb, signExtend_ofNat p (by omega), succ64,
        i64_one, succ64', sw32_64, setWidth_ofNat (p + 1) (by omega), setWidth_ofNat' (p + 1) (by omega)]
      exact hm
    kstep 0
    kstep 3
    tactic =>
      knorm [hr11, hr15, hrax, hr9, signExtend_ofNat b hb, signExtend_ofNat p (by omega), succ64, i64_one, succ64',
        sw32_64, setWidth_ofNat (p + 1) (by omega), setWidth_ofNat' (p + 1) (by omega), succ64'' i (by omega)]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 180. -/
theorem blk_cset (s : MachineData) :
    At 177 s (Post 178 { s.regs with rax := s.regs.r14 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 182-186: `lab[i] = workperm[i]`. -/
theorem blk_copy (s : MachineData) (WP LAB : BitVec 64) (i j : Nat) (v : BitVec 32)
    (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hr11 : s.regs.r11.toBitVec = WP) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr10 : s.regs.r10.toBitVec = LAB) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hv : Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * i)) 4 = some (v.toNat : Int))
    (hm : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 178 s (Post (if i + 1 ≤ j then 178 else 184)
      { s.regs with
          rcx := .ofBitVec (v.setWidth 64), rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 v.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hrax]; exact kread hv
    kstep 1
    case mapped => tactic => knorm [hr10, hrax]; exact hm
    kstep 3
    tactic =>
      knorm [hr10, hrax, hr9, sw32_64, succ64, succ64'' i (by omega), toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      rw [le64' _ _ _ _ (toInt_ofNat64 _ hi1) (toInt_ofNat64 _ hj)]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 187-196: is `cell1` already in `active`? -/
theorem blk_atest (s : MachineData) (A ACT w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 c)
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ACT.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 184 s (Post (if w &&& bit c = 0#64 then 194 else 204)
      { s.regs with
          r11 := .ofBitVec ACT, rcx := .ofBitVec (BitVec.ofNat 64 c),
          rdx := .ofBitVec (ACT + BitVec.ofNat 64 (8 * (c / 64))), rax := .ofBitVec (bit c) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h40
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro af
      sym =>
        kstep 5
        tactic =>
          knorm [hr14, setWidth_ofNat c (by omega), cnt_eq c, sw32_64, sar6 c hc]
          by_cases h0 : c % 64 = 0
          · simp only [h0, Nat.reduceBEq, ↓reduceIte]
            sym =>
              kstep 1
              case hread => tactic => knorm []; exact kread hw
              kstep 0
              kstep 1
              tactic =>
                knorm [setWidth_ofNat' c (by omega), ← bit_eq0 c h0]
                by_cases hz : w &&& bit c = 0#64
                · rw [show (w &&& bit c == 0#64) = true from beq_iff_eq.mpr hz]
                  simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                  kfin
                · rw [show (w &&& bit c == 0#64) = false from beq_eq_false_iff_ne.mpr hz]
                  simp only [hz, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                  kfin
          · simp only [show (c % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
            sym =>
              kstep 0
              tactic =>
                simp only [hlt, ↓reduceIte]
                by_cases h1 : c % 64 = 1
                · simp only [show (c % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
                  sym =>
                    kstep 1
                    case hread => tactic => knorm []; exact kread hw
                    kstep 0
                    kstep 1
                    tactic =>
                      knorm [setWidth_ofNat' c (by omega), ← bit_eq c]
                      by_cases hz : w &&& bit c = 0#64
                      · rw [show (w &&& bit c == 0#64) = true from beq_iff_eq.mpr hz]
                        simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                        kfin
                      · rw [show (w &&& bit c == 0#64) = false from beq_eq_false_iff_ne.mpr hz]
                        simp only [hz, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                        kfin
                · simp only [show (c % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
                  sym =>
                    kstep 1
                    case hread => tactic => knorm []; exact kread hw
                    kstep 0
                    kstep 1
                    tactic =>
                      knorm [setWidth_ofNat' c (by omega), ← bit_eq c]
                      by_cases hz : w &&& bit c = 0#64
                      · rw [show (w &&& bit c == 0#64) = true from beq_iff_eq.mpr hz]
                        simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                        kfin
                      · rw [show (w &&& bit c == 0#64) = false from beq_eq_false_iff_ne.mpr hz]
                        simp only [hz, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                        kfin

/-- Instructions 197-206: `ADDELEMENT(active, cell1)`, `DELELEMENT(active, maxpos)`. -/
theorem blk_aset (s : MachineData) (A ACT D w u : BitVec 64) (c mp : Nat) (hmp : mp < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = D) (hrax : s.regs.rax.toBitVec = bit c)
    (hrdi : s.regs.rdi.toBitVec = A) (hr11 : s.regs.r11.toBitVec = ACT)
    (hw : Mem.loadInt s.dmem D 8 = some (w.toNat : Int))
    (h96 : Mem.loadInt (Mem.storeInt s.dmem D 8 (w ||| bit c).toInt) (A + 96#64) 4 =
      some ((BitVec.ofNat 32 mp).toNat : Int))
    (hu : Mem.loadInt (Mem.storeInt s.dmem D 8 (w ||| bit c).toInt) (ACT + BitVec.ofNat 64 (8 * (mp / 64))) 8 =
      some (u.toNat : Int)) :
    At 194 s (Post 204
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 mp), rax := .ofBitVec (~~~bit mp),
          rdx := .ofBitVec (ACT + BitVec.ofNat 64 (8 * (mp / 64))) }
      s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem D 8 (w ||| bit c).toInt) (ACT + BitVec.ofNat 64 (8 * (mp / 64))) 8
        (u &&& ~~~bit mp).toInt) s.df) := by
  unfold At
  have hlt : mp % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdx]; exact kread hw
    kstep 0
    kstep 1
    case hread => tactic => knorm [hrdx, hrax, hrdi]; exact kread h96
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro af
      sym =>
        kstep 4
        tactic =>
          knorm [hr11, setWidth_ofNat mp (by omega), cnt_eq mp, sw32_64, sar6 mp hmp]
          by_cases h0 : mp % 64 = 0
          · simp only [h0, Nat.reduceBEq, ↓reduceIte]
            sym =>
              kstep 1
              kstep 1
              case hread => tactic => knorm [hrdx, hrax]; exact kread hu
              kstep 0
              tactic =>
                knorm [hrdx, hrax, setWidth_ofNat' mp (by omega), nbit_eq0 mp h0]
                kfin
          · simp only [show (mp % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
            sym =>
              kstep 0
              tactic =>
                simp only [hlt, ↓reduceIte]
                by_cases h1 : mp % 64 = 1
                · simp only [show (mp % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
                  sym =>
                    kstep 1
                    kstep 1
                    case hread => tactic => knorm [hrdx, hrax]; exact kread hu
                    kstep 0
                    tactic =>
                      knorm [hrdx, hrax, setWidth_ofNat' mp (by omega), ← bit_eq mp]
                      kfin
                · simp only [show (mp % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
                  sym =>
                    kstep 1
                    kstep 1
                    case hread => tactic => knorm [hrdx, hrax]; exact kread hu
                    kstep 0
                    tactic =>
                      knorm [hrdx, hrax, setWidth_ofNat' mp (by omega), ← bit_eq mp]
                      kfin

/-- Instructions 225-232: park `prev`, restore the loop registers and `longcode` (to `r15`),
    `cell1 = next`. -/
theorem blk_cdone (s : MachineData) (a b c d : BitVec 64)
    (hz8 : s.zmms.zmm8 = vx a) (hz9 : s.zmms.zmm9 = vx b) (hz10 : s.zmms.zmm10 = vx c)
    (hz11 : s.zmms.zmm11 = vx d) :
    At 224 s (Post 22
      { s.regs with
          r11 := .ofBitVec a, r12 := .ofBitVec b, r13 := .ofBitVec c, r14 := .ofBitVec d,
          r8 := s.regs.rax, r15 := s.regs.r13 }
      { s.zmms with zmm13 := vx s.regs.r12.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 8
    tactic =>
      knorm [hz8, hz9, hz10, hz11, vx_low]
      kfin

/-- Instructions 233-240: return `longcode` (from `r15`), restore the callee-saved registers. -/
theorem blk_done (s : MachineData) (L b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64)
    (hr15 : s.regs.r15.toBitVec = L) (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4)
    (hz5 : s.zmms.zmm5 = vx b5)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 232 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rax := .ofBitVec L, rbx := .ofBitVec b0, rbp := .ofBitVec b1, r12 := .ofBitVec b2,
            r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 8
    tactic =>
      knorm [hr15, hz0, hz1, hz2, hz3, hz4, hz5, vx_low]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.CellsAsm
