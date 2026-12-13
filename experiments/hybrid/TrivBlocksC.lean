import TrivBlocksB

/-!
# Blocks of `refine_trivial`: the partition loop

Instructions 48-73: `labc1 = lab[c1]` (`.Ltest`), the membership test of `labc1` in
`gptr` (`.Lhave`), the swap with `lab[c2]` (which keeps the new `lab[c1]` in `ecx`),
`++c1`, and the split test after the loop. `c2` can reach `cell1 - 1`, so it is
kept as an `Int` (`r9 = ofInt c2`).
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineCells

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout triv]

omit [Kraken.WellFormedLayout triv] in
theorem cnt6 (c : Nat) :
    (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 c))).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 32)]

omit [Kraken.WellFormedLayout triv] in
theorem cnt6' (c : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 c)).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]

omit [Kraken.WellFormedLayout triv] in
theorem bit_eq' (c : Nat) : bit c = (9223372036854775808#64).ushiftRight (c % 64) := rfl

omit [Kraken.WellFormedLayout triv] in
theorem bit_eq0' (c : Nat) (h : c % 64 = 0) : bit c = 9223372036854775808#64 := by
  rw [bit_eq', h]; rfl

omit [Kraken.WellFormedLayout triv] in
theorem shr6 (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 ((BitVec.ofNat 32 c).ushiftRight 6) = BitVec.ofNat 64 (c / 64) := by
  apply BitVec.eq_of_toNat_eq
  have : ((BitVec.ofNat 32 c).ushiftRight 6).toNat = c / 64 := by
    show ((BitVec.ofNat 32 c) >>> 6).toNat = c / 64
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, this]

/-- Instruction 49: `labc1 = lab[c1]`. -/
theorem blk_lload (s : MachineData) (LAB : BitVec 64) (c1 : Nat) (x : BitVec 32)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hld : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4 = some (x.toNat : Int)) :
    At 48 s (Post 50 { s.regs with rcx := .ofBitVec (x.setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hrbp]; exact kread hld
    kstep 0
    tactic =>
      knorm [ofInt_toNat32]
      kfin

/-- Instructions 51-56: is `labc1` in `gptr`? -/
theorem blk_member (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v) (hr13 : s.regs.r13.toBitVec = top)
    (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 50 s (Post (if (w &&& bit v) = 0#64 then 57 else 65)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v / 64)), r15 := .ofBitVec (bit v) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hlt : v % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro af
      sym =>
        kstep 2
        tactic =>
          knorm [hrcx, setWidth_ofNat v (by omega), cnt6 v, cnt6' v, sw32_64', shr6 v (by omega), hr13]
          by_cases h0 : v % 64 = 0
          · simp only [h0, Nat.reduceBEq, ↓reduceIte]
            sym =>
              kstep 1
              case hread => tactic => knorm [hr12]; exact kread hw
              kstep 1
              tactic =>
                knorm [← bit_eq0' v h0]
                by_cases hb : w &&& bit v = 0#64
                · simp only [hb, beq_self_eq_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                  kfin
                · simp only [hb, beq_eq_false_iff_ne.mpr hb, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true, zero_bv]
                  kfin
          · simp only [show (v % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
            sym =>
              kstep 0
              tactic =>
                simp only [hlt, ↓reduceIte]
                by_cases h1 : v % 64 = 1
                · simp only [show (v % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
                  sym =>
                    kstep 1
                    case hread => tactic => knorm [hr12]; exact kread hw
                    kstep 1
                    tactic =>
                      knorm [← bit_eq' v]
                      by_cases hb : w &&& bit v = 0#64
                      · simp only [hb, beq_self_eq_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                        kfin
                      · simp only [hb, beq_eq_false_iff_ne.mpr hb, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true,
                          zero_bv]
                        kfin
                · simp only [show (v % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
                  sym =>
                    kstep 1
                    case hread => tactic => knorm [hr12]; exact kread hw
                    kstep 1
                    tactic =>
                      knorm [← bit_eq' v]
                      by_cases hb : w &&& bit v = 0#64
                      · simp only [hb, beq_self_eq_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                        kfin
                      · simp only [hb, beq_eq_false_iff_ne.mpr hb, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true,
                          zero_bv]
                        kfin

omit [Kraken.WellFormedLayout triv] in
/-- `jg` on 64 bits: `!zf && sf == of`. -/
theorem g64 (a b : BitVec 64) :
    (!((a - b) == 0) && ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt))) =
      decide (b.toInt < a.toInt) := by
  rw [ge64, (sub_facts64 a b).2.2.2.2]
  by_cases h : b.toInt < a.toInt
  · simp [h, Int.le_of_lt h, Int.ne_of_gt h]
  · by_cases h' : a.toInt = b.toInt <;> simp [h, h'] <;> omega

omit [Kraken.WellFormedLayout triv] in
theorem g64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    (!((a - b) == 0#64) && ((a - b).msb == ((a - b).toInt != x - y))) = decide (y < x) := by
  subst hx hy; exact g64 a b

omit [Kraken.WellFormedLayout triv] in
theorem l64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb != ((a - b).toInt != x - y)) = decide (x < y) := by
  subst hx hy; exact l64 a b

omit [Kraken.WellFormedLayout triv] in
theorem toInt_ofInt64 (c : Int) (h1 : -2 ^ 63 ≤ c) (h2 : c < 2 ^ 63) : (BitVec.ofInt 64 c).toInt = c := by
  rw [BitVec.toInt_ofInt, bmod64]; split <;> omega

omit [Kraken.WellFormedLayout triv] in
theorem ofInt_dec (c : Int) : BitVec.ofInt 64 c - 1#64 = BitVec.ofInt 64 (c - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

omit [Kraken.WellFormedLayout triv] in
theorem ofInt_nat64 (c : Nat) : BitVec.ofInt 64 (c : Int) = BitVec.ofNat 64 c := BitVec.ofInt_natCast ..

/-- Instructions 57-63: `lab[c1] = lab[c2]`, `lab[c2] = labc1`, `--c2`; the new `labc1` is the
    value just moved. Continue at `.Lhave` if `c1 ≤ c2`. -/
theorem blk_swap (s : MachineData) (LAB : BitVec 64) (c1 c2 : Nat) (x y : BitVec 32)
    (h1 : c1 < 2 ^ 62) (h2 : c2 < 2 ^ 62)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hrcx : s.regs.rcx.toBitVec = x.setWidth 64)
    (hld : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 = some (y.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4 y.toInt)
      (LAB + BitVec.ofNat 64 (4 * c2)) 4).isSome) :
    At 57 s (Post (if (c1 : Int) ≤ (c2 : Int) - 1 then 50 else 64)
      { s.regs with
          rax := .ofBitVec (y.setWidth 64), rcx := .ofBitVec (y.setWidth 64),
          r9 := .ofBitVec (BitVec.ofInt 64 ((c2 : Int) - 1)) }
      s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4 y.toInt)
        (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 c2 - 1#64 = BitVec.ofInt 64 ((c2 : Int) - 1) := by
    rw [← ofInt_nat64, ofInt_dec]
  have e' : BitVec.ofNat 64 c2 - 1 = BitVec.ofInt 64 ((c2 : Int) - 1) := e
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr9]; exact kread hld
    kstep 1
    case mapped => tactic => knorm [hr10, hrbp, ofInt_toNat32]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr10, hrbp, hr9, ofInt_toNat32, sw32_64']; exact hm2
    kstep 4
    tactic =>
      knorm [hr10, hrbp, hr9, hrcx, ofInt_toNat32, sw32_64', e, e']
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega),
        toInt_ofInt64 ((c2 : Int) - 1) (by omega) (by omega)]
      by_cases h : (c1 : Int) ≤ (c2 : Int) - 1
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 64: `jmp .Lparted`. -/
theorem blk_jparted (s : MachineData) : At 64 s (Post 69 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      kfin

/-- Instructions 66-68: `++c1`; continue at `.Ltest` if `c1 ≤ c2`. -/
theorem blk_in (s : MachineData) (c1 : Nat) (c2 : Int) (h1 : c1 + 1 < 2 ^ 62) (h2 : -2 ^ 62 ≤ c2)
    (h2' : c2 < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1) (hr9 : s.regs.r9.toBitVec = BitVec.ofInt 64 c2) :
    At 65 s (Post (if ((c1 + 1 : Nat) : Int) ≤ c2 then 48 else 69)
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (c1 + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 c1 + 1#64 = BitVec.ofNat 64 (c1 + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 c1 + 1 = BitVec.ofNat 64 (c1 + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 3
    tactic =>
      knorm [hrbp, hr9, e, e']
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofInt64 _ (by omega) (by omega)]
      by_cases h : ((c1 + 1 : Nat) : Int) ≤ c2
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 70-71: no split if `c2 < cell1`. -/
theorem blk_parted (s : MachineData) (cell1 : Nat) (c2 : Int) (h1 : cell1 < 2 ^ 62) (h2 : -2 ^ 62 ≤ c2)
    (h2' : c2 < 2 ^ 62)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hr9 : s.regs.r9.toBitVec = BitVec.ofInt 64 c2) :
    At 69 s (Post (if c2 < (cell1 : Int) then 121 else 72) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, hr9]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofInt64 _ (by omega) (by omega)]
      by_cases h : c2 < (cell1 : Int)
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 72-73: no split if `c1 > cell2`. -/
theorem blk_parted2 (s : MachineData) (c1 cell2 : Nat) (h1 : c1 < 2 ^ 62) (h2 : cell2 < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 cell2) :
    At 72 s (Post (if cell2 < c1 then 121 else 74) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbp, hr14]
      rw [g64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : cell2 < c1
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

end NautyVerified.Hybrid.TrivAsm
