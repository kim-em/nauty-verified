import PsStep

/-!
# Blocks of `permset_core`

Each lemma runs one straight-line block (up to its branch) and states the exact machine data it
ends in. Instruction numbers are positions in `psProgram` (labels count): `0` the entry label,
`6` `.L8` (zero loop body), `9` `.L7` (zero loop test), `14` `.L12` (word load), `18` `.L11`
(bit loop body), `31` `.L10` (next word), `34` `.L9` (word loop test). The shifts by `%cl`
(`blk_bA`, `blk_bC`) split on the count (`0`, `1`, other) for their flags; the registers are the
same in each case.
-/

namespace NautyVerified.Hybrid.PsAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem toNat_ofNat64 (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem l64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb != ((a - b).toInt != x - y)) = decide (x < y) := by
  subst hx hy; exact l64 a b

theorem cnt6' (c : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 c)).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]

theorem succ64 (i : Nat) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem succ64' (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]

theorem ushr6 (a : Nat) (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a) >>> 6 = BitVec.ofNat 64 (a / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

/-- `sarq $6` of a nonnegative value is `/ 64`. -/
theorem sar6 (a : Nat) (ha : a < 2 ^ 63) : (BitVec.ofNat 64 a).sshiftRight 6 = BitVec.ofNat 64 (a / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false, ushr6 a (by omega)]
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp; omega

variable [Kraken.WellFormedLayout ps]

set_option maxRecDepth 20000 in
/-- Instructions 1-5: `m` sign-extended, `pw = perm`, `rax = 0`, `w = 0`. -/
theorem blk_entry (s : MachineData) (m : Nat) (hm : m < 2 ^ 31)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m) :
    At 0 s (Post 9
      { s.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 m), r11 := s.regs.r8, rax := .ofBitVec 0, r8 := .ofBitVec 0 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hdx, BitVec.xor_self, BitVec.setWidth_zero, signExtend_ofNat m hm]
      kfin

/-- Instructions 10-11 (`.L7`): the zero loop's test `j < m`. -/
theorem blk_zt (s : MachineData) (j m : Nat) (hj : j < 2 ^ 62) (hm : m < 2 ^ 62)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 j) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 m) :
    At 9 s (Post (if j < m then 6 else 12) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, hrdx]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : j < m
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 7-8 (`.L8`): `set2[j] = 0`, `++j`. -/
theorem blk_z (s : MachineData) (B : BitVec 64) (j : Nat)
    (hrsi : s.regs.rsi.toBitVec = B) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 j)
    (hrax : s.regs.rax.toBitVec = 0#64)
    (hm : (Mem.loadInt s.dmem (B + BitVec.ofNat 64 (8 * j)) 8).isSome) :
    At 6 s (Post 9 { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (j + 1)) } s.zmms
      (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (8 * j)) 8 (0#64).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hr8]; exact hm
    kstep 1
    tactic =>
      knorm [hrsi, hr8, hrax, succ64, succ64']
      kfin

/-- Instructions 12-13: `w = 0`, to `.L9`. -/
theorem blk_z0 (s : MachineData) :
    At 12 s (Post 34 { s.regs with r8 := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 35-36 (`.L9`): the word loop's test `w < m`. -/
theorem blk_wt (s : MachineData) (w m : Nat) (hw : w < 2 ^ 62) (hm : m < 2 ^ 62)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 w) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 m) :
    At 34 s (Post (if w < m then 14 else 37) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, hrdx]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : w < m
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 15-17 (`.L12`): `setw = set1[w]`; skip an empty word. -/
theorem blk_w (s : MachineData) (A : BitVec 64) (w : Nat) (y : BitVec 64)
    (hrdi : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 w)
    (hld : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (8 * w)) 8 = some (y.toNat : Int)) :
    At 14 s (Post (if y = 0 then 31 else 18) { s.regs with r10 := .ofBitVec y } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi, hr8]; exact kread hld
    kstep 2
    tactic =>
      knorm [BitVec.and_self]
      by_cases h : y = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (y == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 32-33 (`.L10`): `++w`, `pw += 64`. -/
theorem blk_next (s : MachineData) (w : Nat) (PW : BitVec 64)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 w) (hr11 : s.regs.r11.toBitVec = PW) :
    At 31 s (Post 34
      { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (w + 1)), r11 := .ofBitVec (PW + 256#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, hr11, succ64, succ64']
      kfin

/-- Instructions 37-38: `return 0`. -/
theorem blk_ret (s : MachineData) (ra : _root_.Int64)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 37 s (fun u => u.pc = ra ∧
      u.data.regs = { s.regs with rax := .ofBitVec 0, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩


/-- Instructions 19-21 (`.L11`): `b = lzcnt(x)`, `bit[b] = (1 << 63) >> b`. -/
theorem blk_bA (s : MachineData) (x : BitVec 64) (hx : x ≠ 0) (hr10 : s.regs.r10.toBitVec = x) :
    At 18 s (Post 22
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 x.clz.toNat),
          rax := .ofBitVec (0x8000000000000000#64 >>> x.clz.toNat) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hcl' : x.clz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.clz_lt_iff_ne_zero.mpr hx
  obtain ⟨c, hcl, hcdef⟩ : ∃ c, c < 64 ∧ x.clz = BitVec.ofNat 64 c := ⟨x.clz.toNat, hcl', by simp⟩
  have hct : x.clz.toNat = c := by rw [hcdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hct]
  sym =>
    kstep 3
    tactic =>
      knorm [hr10, hcdef, cnt6']
      rw [Nat.mod_eq_of_lt hcl]
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.ushiftRight_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hcl, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl


set_option maxRecDepth 20000 in
/-- Instructions 22-25: clear the bit, `pos = perm[64 w + b]`, `ecx = pos`, `rax = SETWD(pos)`. -/
theorem blk_bB (s : MachineData) (x D PW : BitVec 64) (c p : Nat) (hp : p < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = x) (hrax : s.regs.rax.toBitVec = D)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hr11 : s.regs.r11.toBitVec = PW)
    (hlp : Mem.loadInt s.dmem (PW + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 p).toNat : Int)) :
    At 22 s (Post 26
      { s.regs with
          r10 := .ofBitVec (x ^^^ D), rax := .ofBitVec (BitVec.ofNat 64 (p / 64)),
          rcx := .ofBitVec (BitVec.ofNat 64 p) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hr11, hrcx]; exact kread hlp
    kstep 2
    tactic =>
      knorm [hr10, hrax, ofInt_toNat32, signExtend_ofNat p hp, setWidth_ofNat p (by omega),
        setWidth_ofNat' p (by omega)]
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All, sar6 p (by omega)]
      intro f1 f2
      kfin


/-- Instructions 26-27: `bit[SETBT(pos)] = (1 << 63) >> (pos & 63)`. -/
theorem blk_bC (s : MachineData) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) :
    At 26 s (Post 28 { s.regs with r9 := .ofBitVec (0x8000000000000000#64 >>> (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, cnt6']
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.ushiftRight_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

/-- Instructions 28-30: `set2[q] |= bit`; more bits in the word? -/
theorem blk_bD (s : MachineData) (B z y x : BitVec 64) (q : Nat)
    (hrsi : s.regs.rsi.toBitVec = B) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 q)
    (hr9 : s.regs.r9.toBitVec = z) (hr10 : s.regs.r10.toBitVec = x)
    (hld : Mem.loadInt s.dmem (B + BitVec.ofNat 64 (8 * q)) 8 = some (y.toNat : Int)) :
    At 28 s (Post (if x = 0 then 31 else 18) s.regs s.zmms
      (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (8 * q)) 8 (y ||| z).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrax]; exact kread hld
    kstep 0
    case mapped => tactic => knorm [hrsi, hrax]; rw [hld]; rfl
    kstep 2
    tactic =>
      knorm [hr9, hr10, hrsi, hrax, BitVec.and_self]
      by_cases h : x = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (x == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

end NautyVerified.Hybrid.PsAsm
