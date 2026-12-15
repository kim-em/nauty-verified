import CellsBlocksB

/-!
# Blocks of `refine_cells`: the count loop tails, the no-split path and the exit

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

/-! ### The count loop tails of mode `one` -/

/-- Store `count[cell1]`, `bmin = bmax = cnt`, next member: the first member of mode `one`. -/
theorem blk_ft_one (s : MachineData) (C : BitVec 64) (cn i : Nat) (hcn : cn < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 70 s (Post 73
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 cn), r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 2
    tactic =>
      knorm [hrbx, hr8, hrax, setWidth_ofNat cn (by omega), setWidth_ofNat' cn (by omega), succ64,
        succ64'' i (by omega)]
      kfin

/-- Store `count[i]`; is it `bmin`? (the equality loop of mode `one`) -/
theorem blk_et_one (s : MachineData) (C : BitVec 64) (cn i lo : Nat) (hcn : cn < 2 ^ 31) (hlo : lo < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 79 s (Post (if cn = lo then 82 else 86) s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 2
    tactic =>
      knorm [hrbx, hr8, hrax, hrbp, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega)]
      rw [beq_ofNat32 _ _ (by omega) (by omega)]
      by_cases h : cn = lo
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Next member of the equality loop of mode `one`. -/
theorem blk_ei_one (s : MachineData) (i j : Nat) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 82 s (Post (if i + 1 ≤ j then 73 else 85) { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hr8, hr9, succ64, succ64'' i (by omega)]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Every count of the cell equals `bmin`: to the no-split path (mode `one`). -/
theorem blk_js_one (s : MachineData) : At 85 s (Post 29 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first count unlike `bmin`: `bmax = bmin`, into the min/max update (mode `one`). -/
theorem blk_d_one (s : MachineData) (lo : Nat) (hlo : lo < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) :
    At 86 s (Post 96 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 lo) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbp, setWidth_ofNat lo (by omega), setWidth_ofNat' lo (by omega)]
      kfin

/-- Store `count[i]` (the min/max loop of mode `one`). -/
theorem blk_cs_one (s : MachineData) (C : BitVec 64) (cn i : Nat) (hcn : cn < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 95 s (Post 96 s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hr8, hrax, setWidth_ofNat cn (by omega)]
      kfin

/-- Update `bmin`/`bmax`, next member (the min/max loop of mode `one`). -/
theorem blk_m_one (s : MachineData) (cn i lo hi j : Nat) (hcn : cn < 2 ^ 31)
    (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 96 s (Post (if i + 1 ≤ j then 89 else 104)
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (min lo cn)), rsi := .ofBitVec (BitVec.ofNat 64 (max hi cn)),
          r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 7
    tactic =>
      knorm [hr8, hrax, hrbp, hrsi, hr9, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega),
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

/-- The min/max loop of mode `one` is done: to the split path. -/
theorem blk_jx_one (s : MachineData) : At 104 s (Post 321 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The count loop tails of mode `pair` -/

/-- Store `count[cell1]`, `bmin = bmax = cnt`, next member: the first member of mode `pair`. -/
theorem blk_ft_pair (s : MachineData) (C : BitVec 64) (cn i : Nat) (hcn : cn < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 116 s (Post 119
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 cn), r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 2
    tactic =>
      knorm [hrbx, hr8, hrax, setWidth_ofNat cn (by omega), setWidth_ofNat' cn (by omega), succ64,
        succ64'' i (by omega)]
      kfin

/-- Store `count[i]`; is it `bmin`? (the equality loop of mode `pair`) -/
theorem blk_et_pair (s : MachineData) (C : BitVec 64) (cn i lo : Nat) (hcn : cn < 2 ^ 31) (hlo : lo < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 130 s (Post (if cn = lo then 133 else 137) s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 2
    tactic =>
      knorm [hrbx, hr8, hrax, hrbp, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega)]
      rw [beq_ofNat32 _ _ (by omega) (by omega)]
      by_cases h : cn = lo
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Next member of the equality loop of mode `pair`. -/
theorem blk_ei_pair (s : MachineData) (i j : Nat) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 133 s (Post (if i + 1 ≤ j then 119 else 136) { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hr8, hr9, succ64, succ64'' i (by omega)]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Every count of the cell equals `bmin`: to the no-split path (mode `pair`). -/
theorem blk_js_pair (s : MachineData) : At 136 s (Post 27 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first count unlike `bmin`: `bmax = bmin`, into the min/max update (mode `pair`). -/
theorem blk_d_pair (s : MachineData) (lo : Nat) (hlo : lo < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) :
    At 137 s (Post 152 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 lo) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbp, setWidth_ofNat lo (by omega), setWidth_ofNat' lo (by omega)]
      kfin

/-- Store `count[i]` (the min/max loop of mode `pair`). -/
theorem blk_cs_pair (s : MachineData) (C : BitVec 64) (cn i : Nat) (hcn : cn < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 151 s (Post 152 s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hr8, hrax, setWidth_ofNat cn (by omega)]
      kfin

/-- Update `bmin`/`bmax`, next member (the min/max loop of mode `pair`). -/
theorem blk_m_pair (s : MachineData) (cn i lo hi j : Nat) (hcn : cn < 2 ^ 31)
    (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 152 s (Post (if i + 1 ≤ j then 140 else 160)
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (min lo cn)), rsi := .ofBitVec (BitVec.ofNat 64 (max hi cn)),
          r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 7
    tactic =>
      knorm [hr8, hrax, hrbp, hrsi, hr9, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega),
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

/-- The min/max loop of mode `pair` is done: to the split path. -/
theorem blk_jx_pair (s : MachineData) : At 160 s (Post 321 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The count loop tails of mode `fast` -/

/-- Store `count[cell1]`, `bmin = bmax = cnt`, next member: the first member of mode `fast`. -/
theorem blk_ft_fast (s : MachineData) (C : BitVec 64) (cn i : Nat) (hcn : cn < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 172 s (Post 175
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 cn), r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 2
    tactic =>
      knorm [hrbx, hr8, hrax, setWidth_ofNat cn (by omega), setWidth_ofNat' cn (by omega), succ64,
        succ64'' i (by omega)]
      kfin

/-- Store `count[i]`; is it `bmin`? (the equality loop of mode `fast`) -/
theorem blk_et_fast (s : MachineData) (C : BitVec 64) (cn i lo : Nat) (hcn : cn < 2 ^ 31) (hlo : lo < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 186 s (Post (if cn = lo then 189 else 193) s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 2
    tactic =>
      knorm [hrbx, hr8, hrax, hrbp, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega)]
      rw [beq_ofNat32 _ _ (by omega) (by omega)]
      by_cases h : cn = lo
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Next member of the equality loop of mode `fast`. -/
theorem blk_ei_fast (s : MachineData) (i j : Nat) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 189 s (Post (if i + 1 ≤ j then 175 else 192) { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hr8, hr9, succ64, succ64'' i (by omega)]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Every count of the cell equals `bmin`: to the no-split path (mode `fast`). -/
theorem blk_js_fast (s : MachineData) : At 192 s (Post 27 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first count unlike `bmin`: `bmax = bmin`, into the min/max update (mode `fast`). -/
theorem blk_d_fast (s : MachineData) (lo : Nat) (hlo : lo < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) :
    At 193 s (Post 208 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 lo) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbp, setWidth_ofNat lo (by omega), setWidth_ofNat' lo (by omega)]
      kfin

/-- Store `count[i]` (the min/max loop of mode `fast`). -/
theorem blk_cs_fast (s : MachineData) (C : BitVec 64) (cn i : Nat) (hcn : cn < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 207 s (Post 208 s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hr8, hrax, setWidth_ofNat cn (by omega)]
      kfin

/-- Update `bmin`/`bmax`, next member (the min/max loop of mode `fast`). -/
theorem blk_m_fast (s : MachineData) (cn i lo hi j : Nat) (hcn : cn < 2 ^ 31)
    (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 208 s (Post (if i + 1 ≤ j then 196 else 216)
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (min lo cn)), rsi := .ofBitVec (BitVec.ofNat 64 (max hi cn)),
          r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 7
    tactic =>
      knorm [hr8, hrax, hrbp, hrsi, hr9, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega),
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

/-- The min/max loop of mode `fast` is done: to the split path. -/
theorem blk_jx_fast (s : MachineData) : At 216 s (Post 321 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The count loop tails of mode `mem` -/

/-- Store `count[cell1]`, `bmin = bmax = cnt`, next member: the first member of mode `mem`. -/
theorem blk_ft_mem (s : MachineData) (C : BitVec 64) (cn i : Nat) (hcn : cn < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 241 s (Post 245
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 cn), r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 2
    tactic =>
      knorm [hrbx, hr8, hrax, setWidth_ofNat cn (by omega), setWidth_ofNat' cn (by omega), succ64,
        succ64'' i (by omega)]
      kfin

/-- Store `count[i]`; is it `bmin`? (the equality loop of mode `mem`) -/
theorem blk_et_mem (s : MachineData) (C : BitVec 64) (cn i lo : Nat) (hcn : cn < 2 ^ 31) (hlo : lo < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 269 s (Post (if cn = lo then 273 else 277) s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 2
    tactic =>
      knorm [hrbx, hr8, hrax, hrbp, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega)]
      rw [beq_ofNat32 _ _ (by omega) (by omega)]
      by_cases h : cn = lo
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Next member of the equality loop of mode `mem`. -/
theorem blk_ei_mem (s : MachineData) (i j : Nat) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 273 s (Post (if i + 1 ≤ j then 245 else 276) { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hr8, hr9, succ64, succ64'' i (by omega)]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Every count of the cell equals `bmin`: to the no-split path (mode `mem`). -/
theorem blk_js_mem (s : MachineData) : At 276 s (Post 315 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first count unlike `bmin`: `bmax = bmin`, into the min/max update (mode `mem`). -/
theorem blk_d_mem (s : MachineData) (lo : Nat) (hlo : lo < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) :
    At 277 s (Post 306 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 lo) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbp, setWidth_ofNat lo (by omega), setWidth_ofNat' lo (by omega)]
      kfin

/-- Store `count[i]` (the min/max loop of mode `mem`). -/
theorem blk_cs_mem (s : MachineData) (C : BitVec 64) (cn i : Nat) (hcn : cn < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 304 s (Post 306 s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hr8, hrax, setWidth_ofNat cn (by omega)]
      kfin

/-- Update `bmin`/`bmax`, next member (the min/max loop of mode `mem`). -/
theorem blk_m_mem (s : MachineData) (cn i lo hi j : Nat) (hcn : cn < 2 ^ 31)
    (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) :
    At 306 s (Post (if i + 1 ≤ j then 280 else 314)
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (min lo cn)), rsi := .ofBitVec (BitVec.ofNat 64 (max hi cn)),
          r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 7
    tactic =>
      knorm [hr8, hrax, hrbp, hrsi, hr9, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega),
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

/-- The min/max loop of mode `mem` is done: to the split path. -/
theorem blk_jx_mem (s : MachineData) : At 314 s (Post 321 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The no-split path and the split entry -/

/-- Instruction 28 (`.Lsame`): reload `n`. -/
theorem blk_same (s : MachineData) (A : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 27 s (Post 29 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 n) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 0
    tactic =>
      knorm [ofInt_toNat, ofInt_toNat32, BitVec.ofInt_natCast, setWidth_ofNat' n (by omega)]
      kfin

/-- Instructions 316-320 (`.LsameR`): restore the struct pointer, reload `n` and `posp`. -/
theorem blk_sameR (s : MachineData) (A B : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (hz6 : s.zmms.zmm6 = vx A)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (B.toNat : Int)) :
    At 315 s (Post 29
      { s.regs with
          rdi := .ofBitVec A, rcx := .ofBitVec (BitVec.ofNat 64 n),
          rsi := .ofBitVec (B + BitVec.ofNat 64 (4 * (n + 2))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hz6, vx_low]; exact kread h56
    kstep 1
    case hread => tactic => knorm [hz6, vx_low]; exact kread h80
    kstep 2
    tactic =>
      knorm [hz6, vx_low, ofInt_toNat, ofInt_toNat32, BitVec.ofInt_natCast, setWidth_ofNat' n (by omega), lea_posp]
      kfin

/-- Instructions 322-323 (`.Lsplit0`): restore the struct pointer and `cell1`. -/
theorem blk_lsplit0 (s : MachineData) (A : BitVec 64) (c : Nat)
    (hz6 : s.zmms.zmm6 = vx A) (hz7 : s.zmms.zmm7 = vx (BitVec.ofNat 64 c)) :
    At 321 s (Post 324 { s.regs with rdi := .ofBitVec A, rcx := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hz6, hz7, vx_low]
      kfin

/-- Instructions 466-472: park `prev`, restore the loop registers and `longcode` (to `r15`),
    `cell1 = next`. -/
theorem blk_cdone (s : MachineData) (a b c d : BitVec 64)
    (hz8 : s.zmms.zmm8 = vx a) (hz9 : s.zmms.zmm9 = vx b) (hz10 : s.zmms.zmm10 = vx c)
    (hz11 : s.zmms.zmm11 = vx d) :
    At 465 s (Post 22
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

/-- Instructions 474-481: return `longcode` (from `r15`), restore the callee-saved registers. -/
theorem blk_done (s : MachineData) (L b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64)
    (hr15 : s.regs.r15.toBitVec = L) (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4)
    (hz5 : s.zmms.zmm5 = vx b5)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 473 s (fun u => u.pc = ra ∧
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
