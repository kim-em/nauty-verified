import TrivBlocksC

/-!
# Blocks of `refine_trivial`: a cell that splits, the relink and the return

Instructions 154-225: `ptn[c2] = level`, `posp[cell1] = c2`, `posp[c1] = cell2`,
`longcode = MASH(longcode, c2)`, `++*numcells`,
the choice of the fragment added to `active` (with `hint`), the relink of the cell
list, the step to the next cell when the cell does not split, and the return.
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineCells

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout triv]

omit [Kraken.WellFormedLayout triv] in
theorem mash_bv' (L x : Nat) (hL : L < 2 ^ 63) (hx : x < 2 ^ 31) :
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

omit [Kraken.WellFormedLayout triv] in
theorem ofNat_add' (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

omit [Kraken.WellFormedLayout triv] in
theorem ofNat_toNat_add (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat + y.toNat) = x + y := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- The memory after a split's three `int` stores: `ptn[c2] = level`, `posp[cell1] = c2`,
    `posp[c1] = cell2`. -/
def splitMem (m : DataMem) (PT PP : BitVec 64) (lv : BitVec 32) (c1 c2 cell1 cell2 : Nat) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt m (PT + BitVec.ofNat 64 (4 * c2)) 4 lv.toInt)
    (PP + BitVec.ofNat 64 (4 * cell1)) 4 (BitVec.ofNat 32 c2).toInt)
    (PP + BitVec.ofNat 64 (4 * c1)) 4 (BitVec.ofNat 32 cell2).toInt

set_option maxRecDepth 20000 in
/-- Instructions 154-169 (`.Lsplit`): `ptn[c2] = level` (`ptn` and `level` reloaded from the struct), `posp[cell1] = c2`,
    `posp[c1] = cell2`, `longcode = MASH(longcode, c2)`, `++*numcells`; add `c1` to `active`
    if `c2 - cell1 ≥ cell2 - c1`. -/
theorem blk_split (s : MachineData) (A PT PP NC : BitVec 64) (lv y : BitVec 32) (c1 c2 cell1 cell2 L : Nat)
    (h1 : c1 < 2 ^ 31) (h2 : c2 < 2 ^ 31) (h3 : cell1 < 2 ^ 31) (h4 : cell2 < 2 ^ 31) (hL : L < 2 ^ 63)
    (hA : s.regs.rdi.toBitVec = A) (hr11 : s.regs.r11.toBitVec = PP)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 cell2)
    (hz12 : s.zmms.zmm12 = vx (BitVec.ofNat 64 L))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (PT.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 4 = some (lv.toNat : Int))
    (hmp : (Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * c2)) 4).isSome)
    (hmq : (Mem.loadInt (Mem.storeInt s.dmem (PT + BitVec.ofNat 64 (4 * c2)) 4 lv.toInt)
      (PP + BitVec.ofNat 64 (4 * cell1)) 4).isSome)
    (hmr : (Mem.loadInt (Mem.storeInt (Mem.storeInt s.dmem (PT + BitVec.ofNat 64 (4 * c2)) 4 lv.toInt)
      (PP + BitVec.ofNat 64 (4 * cell1)) 4 (BitVec.ofNat 32 c2).toInt) (PP + BitVec.ofNat 64 (4 * c1)) 4).isSome)
    (h24 : Mem.loadInt (splitMem s.dmem PT PP lv c1 c2 cell1 cell2) (A + 24#64) 8 = some (NC.toNat : Int))
    (hy : Mem.loadInt (splitMem s.dmem PT PP lv c1 c2 cell1 cell2) NC 4 = some (y.toNat : Int)) :
    At 153 s (Post (if cell1 + cell2 ≤ c2 + c1 then 185 else 170)
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (c2 + c1)), rcx := .ofBitVec (BitVec.ofNat 64 (cell1 + cell2)),
          rdx := .ofBitVec (lv.setWidth 64) }
      { s.zmms with zmm12 := vx (BitVec.ofNat 64 (mash L c2)) }
      (Mem.storeInt (splitMem s.dmem PT PP lv c1 c2 cell1 cell2) NC 4 (y + 1).toInt)
      s.df) := by
  unfold At
  unfold splitMem at h24 hy ⊢
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    case mapped => tactic => knorm [ofInt_toNat, hr9]; exact hmp
    kstep 1
    case mapped => tactic => knorm [ofInt_toNat, hr9, sw32_64', hr11, hr8]; exact hmq
    kstep 1
    case mapped => tactic =>
      knorm [ofInt_toNat, hr9, sw32_64', hr11, hr8, hrbp, setWidth_ofNat c2 (by omega)]; exact hmr
    kstep 6
    case hread => tactic =>
      knorm [ofInt_toNat, hA, hr9, sw32_64', hr11, hr8, hrbp, hr14, setWidth_ofNat c2 (by omega),
        setWidth_ofNat cell2 (by omega)]; exact kread h24
    kstep 1
    case hread => tactic =>
      knorm [ofInt_toNat, hr9, sw32_64', hr11, hr8, hrbp, hr14, setWidth_ofNat c2 (by omega),
        setWidth_ofNat cell2 (by omega)]; exact kread hy
    kstep 0
    case mapped => tactic =>
      knorm [ofInt_toNat, hr9, sw32_64', hr11, hr8, hrbp, hr14, setWidth_ofNat c2 (by omega),
        setWidth_ofNat cell2 (by omega)]; rw [hy]; rfl
    kstep 4
    tactic =>
      knorm [hr11, hr9, hz12, vx_low, sw32_64', ofInt_toNat, ofInt_toNat32, hrbp, hr8, hr14,
        setWidth_ofNat c2 (by omega), setWidth_ofNat cell2 (by omega),
        BitVec.mul_one, ofNat_add', mash_bv' L c2 hL h2]
      rw [ge64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : cell1 + cell2 ≤ c2 + c1
      · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All]
        refine Eventually.done _ ⟨rfl, ?_, ?_, rfl, rfl⟩ <;>
          knorm [BitVec.mul_one, ofNat_toNat_add, ofNat_add', mash_bv' L c2 hL h2, hrbp, hr8, hr14, hr9]
      · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        refine Eventually.done _ ⟨rfl, ?_, ?_, rfl, rfl⟩ <;>
          knorm [BitVec.mul_one, ofNat_toNat_add, ofNat_add', mash_bv' L c2 hL h2, hrbp, hr8, hr14, hr9]

omit [Kraken.WellFormedLayout triv] in
theorem sar6' (c : Nat) (hc : c < 2 ^ 31) :
    BitVec.signExtend 64 ((BitVec.ofNat 32 c).sshiftRight 6) = BitVec.ofNat 64 (c / 64) := by
  have : (BitVec.ofNat 32 c).sshiftRight 6 = BitVec.ofNat 32 (c / 64) := by
    rw [BitVec.sshiftRight_eq_of_msb_false]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [this, signExtend_ofNat _ (by omega)]

omit [Kraken.WellFormedLayout triv] in
theorem cnt6'' (c : Nat) :
    (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 c))).toNat &&& 63 = c % 64 := cnt6 c

/-- Instructions 170-179: `ADDELEMENT(active, cell1)` unless `cell1` is already in `active`. -/
theorem blk_act1 (s : MachineData) (A ACT w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ACT.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 170 s (Post (if w &&& bit c = 0#64 then 180 else 185)
      { s.regs with
          rax := .ofBitVec (bit c), r15 := .ofBitVec (ACT + BitVec.ofNat 64 (8 * (c / 64))),
          rcx := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro af
      sym =>
        kstep 5
        tactic =>
          knorm [hr8, setWidth_ofNat c (by omega), cnt6'' c, cnt6' c, sw32_64', sar6' c hc]
          by_cases h0 : c % 64 = 0
          · simp only [h0, Nat.reduceBEq, ↓reduceIte]
            sym =>
              kstep 1
              case hread => tactic => knorm []; exact kread hw
              kstep 1
              tactic =>
                knorm [← bit_eq0' c h0, setWidth_ofNat' c (by omega)]
                by_cases hb : w &&& bit c = 0#64
                · simp only [hb, beq_self_eq_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                  kfin
                · simp only [hb, beq_eq_false_iff_ne.mpr hb, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true, zero_bv]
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
                    kstep 1
                    tactic =>
                      knorm [← bit_eq' c, setWidth_ofNat' c (by omega)]
                      by_cases hb : w &&& bit c = 0#64
                      · simp only [hb, beq_self_eq_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                        kfin
                      · simp only [hb, beq_eq_false_iff_ne.mpr hb, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true, zero_bv]
                        kfin
                · simp only [show (c % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
                  sym =>
                    kstep 1
                    case hread => tactic => knorm []; exact kread hw
                    kstep 1
                    tactic =>
                      knorm [← bit_eq' c, setWidth_ofNat' c (by omega)]
                      by_cases hb : w &&& bit c = 0#64
                      · simp only [hb, beq_self_eq_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                        kfin
                      · simp only [hb, beq_eq_false_iff_ne.mpr hb, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true, zero_bv]
                        kfin

/-- Instructions 180-182: `ADDELEMENT(active, cell1)`; set `hint` if `c2 = cell1`. -/
theorem blk_act1add (s : MachineData) (W w : BitVec 64) (c c2 : Nat) (hc : c < 2 ^ 63) (hc2 : c2 < 2 ^ 63)
    (hr15 : s.regs.r15.toBitVec = W) (hrax : s.regs.rax.toBitVec = bit c)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2)
    (hw : Mem.loadInt s.dmem W 8 = some (w.toNat : Int)) :
    At 180 s (Post (if c2 = c then 183 else 198) s.regs s.zmms (Mem.storeInt s.dmem W 8 (w ||| bit c).toInt)
      s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr15]; exact kread hw
    kstep 0
    kstep 2
    tactic =>
      knorm [hr15, hrax, hr8, hr9, beq_sub64' c2 c (by omega) (by omega)]
      by_cases h : c2 = c
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 183-184: `hint = cell1`. -/
theorem blk_hint1 (s : MachineData) (A : BitVec 64) (c : Nat) (hc : c < 2 ^ 32)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hm : (Mem.loadInt s.dmem (A + 72#64) 4).isSome) :
    At 183 s (Post 198 s.regs s.zmms (Mem.storeInt s.dmem (A + 72#64) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    tactic =>
      knorm [hA, hr8, setWidth_ofNat c hc]
      kfin

/-- Instructions 186-196: `ADDELEMENT(active, c1)`; set `hint` if `c1 = cell2`. -/
theorem blk_act2 (s : MachineData) (A ACT w : BitVec 64) (c cell2 : Nat) (hc : c < 2 ^ 31)
    (hc2 : cell2 < 2 ^ 63)
    (hA : s.regs.rdi.toBitVec = A) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 cell2)
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ACT.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 185 s (Post (if c = cell2 then 197 else 198)
      { s.regs with
          rax := .ofBitVec (bit c), r15 := .ofBitVec (ACT + BitVec.ofNat 64 (8 * (c / 64))),
          rcx := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms (Mem.storeInt s.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (w ||| bit c).toInt) s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro af
      sym =>
        kstep 5
        tactic =>
          knorm [hrbp, setWidth_ofNat c (by omega), cnt6'' c, cnt6' c, sw32_64', sar6' c hc]
          by_cases h0 : c % 64 = 0
          · simp only [h0, Nat.reduceBEq, ↓reduceIte]
            sym =>
              kstep 1
              case hread => tactic => knorm []; exact kread hw
              kstep 0
              kstep 2
              tactic =>
                knorm [← bit_eq0' c h0, setWidth_ofNat' c (by omega), hr14, hrbp, beq_sub64' c cell2 (by omega) (by omega)]
                by_cases h : c = cell2
                · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                  kfin
                · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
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
                    kstep 2
                    tactic =>
                      knorm [← bit_eq' c, setWidth_ofNat' c (by omega), hr14, hrbp, beq_sub64' c cell2 (by omega) (by omega)]
                      by_cases h : c = cell2
                      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                        kfin
                      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                        kfin
                · simp only [show (c % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
                  sym =>
                    kstep 1
                    case hread => tactic => knorm []; exact kread hw
                    kstep 0
                    kstep 2
                    tactic =>
                      knorm [← bit_eq' c, setWidth_ofNat' c (by omega), hr14, hrbp, beq_sub64' c cell2 (by omega) (by omega)]
                      by_cases h : c = cell2
                      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                        kfin
                      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                        kfin

/-- Instruction 197: `hint = c1`. -/
theorem blk_hint2 (s : MachineData) (A : BitVec 64) (c : Nat) (hc : c < 2 ^ 32)
    (hA : s.regs.rdi.toBitVec = A) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c)
    (hm : (Mem.loadInt s.dmem (A + 72#64) 4).isSome) :
    At 197 s (Post 198 s.regs s.zmms (Mem.storeInt s.dmem (A + 72#64) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 0
    tactic =>
      knorm [hA, hrbp, setWidth_ofNat c hc]
      kfin

/-- Instructions 199-200: `next = count[cell1]`, `count[c1] = next`. -/
theorem blk_link1 (s : MachineData) (C : BitVec 64) (c cell1 : Nat) (x : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c)
    (hx : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * cell1)) 4 = some (x.toNat : Int))
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4).isSome) :
    At 198 s (Post 201 { s.regs with rax := .ofBitVec (x.signExtend 64) } s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4 x.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hr8]; exact kread hx
    kstep 1
    case mapped => tactic => knorm [hrbx, hrbp]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hrbp, sw_sext, ofInt_toNat32]
      kfin

/-- Instructions 201-204: `count[cell1] = c1`, `prev = c1`, `cell1 = next`. -/
theorem blk_link2 (s : MachineData) (C : BitVec 64) (c cell1 : Nat) (hc : c < 2 ^ 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * cell1)) 4).isSome) :
    At 201 s (Post 22 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 c), r8 := s.regs.rax } s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * cell1)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 3
    tactic =>
      knorm [hrbx, hrbp, hr8, setWidth_ofNat c hc]
      kfin

/-- Instructions 206-208: a cell that does not split: `prev = cell1`, `cell1 = count[cell1]`. -/
theorem blk_nosplit (s : MachineData) (C : BitVec 64) (cell1 : Nat) (x : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hx : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * cell1)) 4 = some (x.toNat : Int)) :
    At 205 s (Post 22
      { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 cell1), r8 := .ofBitVec (x.signExtend 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    case hread => tactic => knorm [hrbx, hr8]; exact kread hx
    kstep 1
    tactic =>
      knorm [hr8, ofInt_toNat32]
      kfin

/-- Instructions 218-225: return `longcode`, restore the callee-saved registers. -/
theorem blk_done (s : MachineData) (L b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64)
    (hz12 : s.zmms.zmm12 = vx L) (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4)
    (hz5 : s.zmms.zmm5 = vx b5)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 217 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rax := .ofBitVec L, rbx := .ofBitVec b0, rbp := .ofBitVec b1, r12 := .ofBitVec b2,
            r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 8
    tactic =>
      knorm [hz12, hz0, hz1, hz2, hz3, hz4, hz5, vx_low]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.TrivAsm
