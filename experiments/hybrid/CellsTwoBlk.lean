import CellsStep

/-!
# Blocks of `refine_cells`: the two-valued split path

The straight-line blocks of `.Lsplit` up to `.Lfixed`, including the two-valued path
(`.Ltwo`, `.Ltsum`, `.Ltplace`, `.Ltp`). Each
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
private theorem sw32_64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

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

omit [Kraken.WellFormedLayout cells] in
private theorem lea_posp (B : BitVec 64) (n : Nat) :
    B + BitVec.ofNat 64 (4 * n) + BitVec.ofInt 64 (Int64.toInt 8) = B + BitVec.ofNat 64 (4 * (n + 2)) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 8) = BitVec.ofNat 64 8 by decide,
    show 4 * (n + 2) = 4 * n + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]

omit [Kraken.WellFormedLayout cells] in
private theorem beq_ofNat32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0#32) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0#32 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]


omit [Kraken.WellFormedLayout cells] in
private theorem sub32 (c lo : Nat) (hc : c < 2 ^ 32) (h : lo ≤ c) :
    BitVec.ofNat 32 c - BitVec.ofNat 32 lo = BitVec.ofNat 32 (c - lo) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]; omega

omit [Kraken.WellFormedLayout cells] in
private theorem add32 (a b : Nat) (h : a + b < 2 ^ 32) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  rw [BitVec.ofNat_add]

omit [Kraken.WellFormedLayout cells] in
private theorem twr32 (c1 c2 h : Nat) (hc : c1 ≤ c2) (hc2 : c2 < 2 ^ 31) (hh : h ≤ c2 + 1 - c1) :
    BitVec.ofNat 32 c2 - BitVec.ofNat 32 c1 + 1 - BitVec.ofNat 32 h = BitVec.ofNat 32 (c2 + 1 - c1 - h) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

omit [Kraken.WellFormedLayout cells] in
private theorem cond0 (lo : Nat) :
    (!(BitVec.ofNat 32 lo - BitVec.ofNat 32 lo == 0#32) && ((BitVec.ofNat 32 lo - BitVec.ofNat 32 lo).msb ==
      ((BitVec.ofNat 32 lo - BitVec.ofNat 32 lo).toInt != (lo : Int) - lo))) = false := by simp

omit [Kraken.WellFormedLayout cells] in
private theorem cond1 (lo : Nat) :
    (!(BitVec.ofNat 32 (lo + 1 - lo) == 0#32) && ((BitVec.ofNat 32 (lo + 1 - lo)).msb ==
      ((BitVec.ofNat 32 (lo + 1 - lo)).toInt != ((lo + 1 : Nat) : Int) - lo))) = true := by
  rw [show lo + 1 - lo = 1 by omega, show ((lo + 1 : Nat) : Int) - lo = 1 by omega]; decide

omit [Kraken.WellFormedLayout cells] in
private theorem one_z (lo : Nat) : BitVec.setWidth 64 (BitVec.ofNat 32 (lo + 1 - lo)) = 1#64 := by
  rw [show lo + 1 - lo = 1 by omega]; decide

omit [Kraken.WellFormedLayout cells] in
private theorem xor_z (x : BitVec 32) : BitVec.setWidth 64 (x ^^^ x) = 0#64 := by simp

omit [Kraken.WellFormedLayout cells] in
private theorem addr_z (p : Nat) (hp : p < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 p)) * 4#64 = BitVec.ofNat 64 (4 * p) := by
  rw [setWidth_ofNat p hp, setWidth_ofNat' p hp]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

omit [Kraken.WellFormedLayout cells] in
private theorem addr_z' (p : Nat) (hp : p < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 p) * 4#64 = BitVec.ofNat 64 (4 * p) := by
  rw [setWidth_ofNat' p hp]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

omit [Kraken.WellFormedLayout cells] in
private theorem lea1 (lo : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 64 lo + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (lo + 1) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 1 by decide, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

/-- `.Lsplit` after its two reloads (instructions 324-334): park four loop registers and
    `bmin` (in `xmm12`); `longcode` to `r13`, `bucket` to `r15`, `r14 = cell1`; to `.Ltwo` if
    `bmin + 1 = bmax`. -/
theorem blk_split (s : MachineData) (A B : BitVec 64) (lo hi : Nat) (hlo : lo + 1 < 2 ^ 31)
    (hhi : hi < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi)
    (hrdi : s.regs.rdi.toBitVec = A)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (B.toNat : Int)) :
    At 324 s (Post (if lo + 1 = hi then 535 else 335)
      { s.regs with
          r13 := s.regs.r15, r15 := .ofBitVec B, r14 := s.regs.rcx,
          rax := .ofBitVec (BitVec.ofNat 64 (lo + 1)) }
      { s.zmms with
          zmm8 := vx s.regs.r11.toBitVec, zmm9 := vx s.regs.r12.toBitVec,
          zmm10 := vx s.regs.r13.toBitVec, zmm11 := vx s.regs.r14.toBitVec,
          zmm12 := vx s.regs.rbp.toBitVec }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 6
    case hread => tactic => knorm [hrdi]; exact kread h56
    kstep 5
    tactic =>
      knorm [hrbp, hrsi, ofInt_toNat, lea1, sw32_64, setWidth_ofNat' (lo + 1) (by omega), setWidth_ofNat (lo + 1) (by omega),
        setWidth_ofNat hi (by omega), beq_ofNat32 (lo + 1) hi (by omega) (by omega)]
      by_cases h : lo + 1 = hi
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 335: `eax = bmin`. -/
theorem blk_split0 (s : MachineData) (lo : Nat) (hlo : lo < 2 ^ 32)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) :
    At 335 s (Post 336 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 lo) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrbp, setWidth_ofNat lo hlo, setWidth_ofNat' lo hlo]
      kfin

/-- Instructions 401-406: load `workperm`, `rax = cell1`, `rcx = bmin` (from `xmm12`);
    to `.Ltplace` if `bmin + 1 = bmax`. -/
theorem blk_gtail (s : MachineData) (A WP : BitVec 64) (lo hi : Nat) (hlo : lo + 1 < 2 ^ 31)
    (hhi : hi < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (WP.toNat : Int))
    (hz12 : s.zmms.zmm12 = vx (BitVec.ofNat 64 lo)) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) :
    At 401 s (Post (if lo + 1 = hi then 552 else 407)
      { s.regs with
          r11 := .ofBitVec WP, rax := s.regs.r14, rcx := .ofBitVec (BitVec.ofNat 64 lo),
          rdx := .ofBitVec (BitVec.ofNat 64 (lo + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h64
    kstep 5
    tactic =>
      knorm [hz12, vx_low, hrsi, lea1, sw32_64, setWidth_ofNat' (lo + 1) (by omega), setWidth_ofNat (lo + 1) (by omega),
        setWidth_ofNat hi (by omega), beq_ofNat32 (lo + 1) hi (by omega) (by omega)]
      by_cases h : lo + 1 = hi
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin


/-! ## The two-valued path -/

omit [Kraken.WellFormedLayout cells] in
private theorem addr_p4 (B : BitVec 64) (lo : Nat) :
    B + BitVec.ofNat 64 (4 * lo) + BitVec.ofInt 64 (Int64.toInt 4) = B + BitVec.ofNat 64 (4 * (lo + 1)) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 by decide,
    show 4 * (lo + 1) = 4 * lo + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc]

/-- `.Ltwo` (instructions 535-537): `rax = cell1`, `edx = 0`. -/
theorem blk_tset (s : MachineData) :
    At 535 s (Post 538 { s.regs with rax := s.regs.r14, rdx := .ofBitVec 0#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [xor_z]
      kfin

/-- `.Ltsum` (instructions 538-544): `edx += count[i] - bmin`. -/
theorem blk_tsum (s : MachineData) (C : BitVec 64) (i c lo acc j : Nat) (hc : c < 2 ^ 31) (hlo : lo ≤ c)
    (hacc : acc + (c - lo) < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = C) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 acc)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hcl : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 538 s (Post (if i + 1 ≤ j then 538 else 545)
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (c - lo)), rdx := .ofBitVec (BitVec.ofNat 64 (acc + (c - lo))),
          rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hrax]; exact kread hcl
    kstep 5
    tactic =>
      knorm [hrbp, hrdx, hrax, hr9, setWidth_ofNat lo (by omega), setWidth_ofNat acc (by omega),
        sub32 c lo (by omega) hlo, add32 acc (c - lo) (by omega), setWidth_ofNat' (c - lo) (by omega),
        setWidth_ofNat' (acc + (c - lo)) (by omega), succ64, succ64'' i (by omega),
        toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      rw [le64' _ _ _ _ (toInt_ofNat64 _ hi1) (toInt_ofNat64 _ hj)]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 545-551: `bucket[bmin] = cell2 + 1 - cell1 - h`, `bucket[bmin + 1] = h`; to `.Lgpre`. -/
theorem blk_twrite (s : MachineData) (B : BitVec 64) (c1 c2 lo h : Nat) (hc : c1 ≤ c2) (hc2 : c2 < 2 ^ 31)
    (hh : h ≤ c2 + 1 - c1)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 h) (hr15 : s.regs.r15.toBitVec = B)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hm0 : (Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * lo)) 4).isSome)
    (hm1 : (Mem.loadInt (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * lo)) 4
      (BitVec.ofNat 32 (c2 + 1 - c1 - h)).toInt) (B + BitVec.ofNat 64 (4 * (lo + 1))) 4).isSome) :
    At 545 s (Post 348 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c2 + 1 - c1 - h)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * lo)) 4
        (BitVec.ofNat 32 (c2 + 1 - c1 - h)).toInt) (B + BitVec.ofNat 64 (4 * (lo + 1))) 4
        (BitVec.ofNat 32 h).toInt) s.df) := by
  unfold At
  sym =>
    kstep 4
    kstep 1
    case mapped => tactic =>
      knorm [hr9, hr14, hrdx, hr15, hrbp, setWidth_ofNat c2 (by omega), setWidth_ofNat c1 (by omega),
        setWidth_ofNat h (by omega), sw32_64, twr32 c1 c2 h hc hc2 hh]
      exact hm0
    kstep 1
    case mapped => tactic =>
      knorm [hr9, hr14, hrdx, hr15, hrbp, setWidth_ofNat c2 (by omega), setWidth_ofNat c1 (by omega),
        setWidth_ofNat h (by omega), sw32_64, twr32 c1 c2 h hc hc2 hh, addr_p4]
      exact hm1
    kstep 1
    tactic =>
      knorm [hr9, hr14, hrdx, hr15, hrbp, setWidth_ofNat c2 (by omega), setWidth_ofNat c1 (by omega),
        setWidth_ofNat h (by omega), sw32_64, twr32 c1 c2 h hc hc2 hh, addr_p4,
        setWidth_ofNat' (c2 + 1 - c1 - h) (by omega), setWidth_ofNat (c2 + 1 - c1 - h) (by omega)]
      kfin

/-- `.Ltplace` (instructions 552-554): `r8 = bucket[bmin]`, `r12 = bucket[bmin + 1]`. -/
theorem blk_tpinit (s : MachineData) (B : BitVec 64) (lo : Nat) (x0 x1 : BitVec 32)
    (hr15 : s.regs.r15.toBitVec = B) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 lo)
    (h0 : Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * lo)) 4 = some (x0.toNat : Int))
    (h1 : Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * (lo + 1))) 4 = some (x1.toNat : Int)) :
    At 552 s (Post 555
      { s.regs with r8 := .ofBitVec (x0.signExtend 64), r12 := .ofBitVec (x1.signExtend 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr15, hrcx]; exact kread h0
    kstep 1
    case hread => tactic => knorm [hr15, hrcx, addr_p4]; exact kread h1
    kstep 0
    tactic =>
      knorm [hr15, hrcx, addr_p4]
      kfin

/-- `.Ltp` (instructions 555-568) for a count `bmin`: `workperm[p0++] = lab[i]`. -/
theorem blk_tp0 (s : MachineData) (C LAB WP X0 X1 : BitVec 64) (i lo j p : Nat) (v : BitVec 32)
    (hlo : lo + 1 < 2 ^ 31) (hp : p < 2 ^ 32) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = C) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 lo) (hr8 : s.regs.r8.toBitVec = X0)
    (hr12 : s.regs.r12.toBitVec = X1) (hr10 : s.regs.r10.toBitVec = LAB)
    (hr11 : s.regs.r11.toBitVec = WP) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hp0 : X0.setWidth 32 = BitVec.ofNat 32 p)
    (hc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 lo).toNat : Int))
    (hv : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some (v.toNat : Int))
    (hm : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * p)) 4).isSome) :
    At 555 s (Post (if i + 1 ≤ j then 555 else 569)
      { s.regs with
          rdx := .ofBitVec 0#64, rbp := .ofBitVec (BitVec.ofNat 64 p), rsi := .ofBitVec (v.setWidth 64),
          r8 := .ofBitVec (X0 + 1), rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (WP + BitVec.ofNat 64 (4 * p)) 4 v.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hrax]; exact kread hc
    kstep 4
    kstep 1
    case hread => tactic => knorm [hr10, hrax]; exact kread hv
    kstep 1
    case mapped => tactic =>
      knorm [hr11, hr8, hr12, hrcx, hp0, setWidth_ofNat lo (by omega), setWidth_ofNat' p hp,
        sw32_64, toInt_ofNat32 lo (by omega), toInt_ofNat32 (lo + 1) (by omega),
        addr_z p hp, addr_z' p hp, sub32 (lo + 1) lo (by omega) (by omega), cond0, cond1, one_z, Bool.false_eq_true, ↓reduceIte]
      exact hm
    kstep 6
    tactic =>
      knorm [hr11, hr8, hr12, hrcx, hrax, hr9, hp0, setWidth_ofNat lo (by omega), setWidth_ofNat' p hp,
        sw32_64, toInt_ofNat32 lo (by omega), toInt_ofNat32 (lo + 1) (by omega),
        addr_z p hp, addr_z' p hp, sub32 (lo + 1) lo (by omega) (by omega), cond0, cond1, one_z, Bool.false_eq_true, ↓reduceIte, succ64, succ64'' i (by omega),
        toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      rw [le64' _ _ _ _ (toInt_ofNat64 _ hi1) (toInt_ofNat64 _ hj)]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- `.Ltp` (instructions 555-568) for a count `bmin + 1`: `workperm[p1++] = lab[i]`. -/
theorem blk_tp1 (s : MachineData) (C LAB WP X0 X1 : BitVec 64) (i lo j p : Nat) (v : BitVec 32)
    (hlo : lo + 1 < 2 ^ 31) (hp : p < 2 ^ 32) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = C) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 lo) (hr8 : s.regs.r8.toBitVec = X0)
    (hr12 : s.regs.r12.toBitVec = X1) (hr10 : s.regs.r10.toBitVec = LAB)
    (hr11 : s.regs.r11.toBitVec = WP) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hp1 : X1.setWidth 32 = BitVec.ofNat 32 p)
    (hc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 (lo + 1)).toNat : Int))
    (hv : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some (v.toNat : Int))
    (hm : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * p)) 4).isSome) :
    At 555 s (Post (if i + 1 ≤ j then 555 else 569)
      { s.regs with
          rdx := .ofBitVec 1#64, rbp := .ofBitVec (BitVec.ofNat 64 p), rsi := .ofBitVec (v.setWidth 64),
          r12 := .ofBitVec (X1 + 1), r8 := .ofBitVec X0, rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (WP + BitVec.ofNat 64 (4 * p)) 4 v.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hrax]; exact kread hc
    kstep 4
    kstep 1
    case hread => tactic => knorm [hr10, hrax]; exact kread hv
    kstep 1
    case mapped => tactic =>
      knorm [hr11, hr8, hr12, hrcx, hp1, setWidth_ofNat lo (by omega), setWidth_ofNat' p hp,
        sw32_64, toInt_ofNat32 lo (by omega), toInt_ofNat32 (lo + 1) (by omega),
        addr_z p hp, addr_z' p hp, sub32 (lo + 1) lo (by omega) (by omega), cond0, cond1, one_z, Bool.false_eq_true, ↓reduceIte]
      exact hm
    kstep 6
    tactic =>
      knorm [hr11, hr8, hr12, hrcx, hrax, hr9, hp1, setWidth_ofNat lo (by omega), setWidth_ofNat' p hp,
        sw32_64, toInt_ofNat32 lo (by omega), toInt_ofNat32 (lo + 1) (by omega),
        addr_z p hp, addr_z' p hp, sub32 (lo + 1) lo (by omega) (by omega), cond0, cond1, one_z, Bool.false_eq_true, ↓reduceIte, succ64, succ64'' i (by omega),
        toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      rw [le64' _ _ _ _ (toInt_ofNat64 _ hi1) (toInt_ofNat64 _ hj)]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 569-571: store `p0`, `p1` back to `bucket[bmin]`, `bucket[bmin + 1]`; to `.Lpcopy`. -/
theorem blk_tstore (s : MachineData) (B X0 X1 : BitVec 64) (lo : Nat)
    (hr15 : s.regs.r15.toBitVec = B) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 lo)
    (hr8 : s.regs.r8.toBitVec = X0) (hr12 : s.regs.r12.toBitVec = X1)
    (hm0 : (Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * lo)) 4).isSome)
    (hm1 : (Mem.loadInt (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * lo)) 4 (X0.setWidth 32).toInt)
      (B + BitVec.ofNat 64 (4 * (lo + 1))) 4).isSome) :
    At 569 s (Post 417 s.regs s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * lo)) 4 (X0.setWidth 32).toInt)
        (B + BitVec.ofNat 64 (4 * (lo + 1))) 4 (X1.setWidth 32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr15, hrcx]; exact hm0
    kstep 1
    case mapped => tactic => knorm [hr15, hrcx, hr8, addr_p4]; exact hm1
    kstep 1
    tactic =>
      knorm [hr15, hrcx, hr8, hr12, addr_p4]
      kfin

end NautyVerified.Hybrid.CellsAsm
