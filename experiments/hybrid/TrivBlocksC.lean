import TrivBlocksB

/-!
# Blocks of `refine_trivial`: the partition loop

Instructions 53-152: `c1 = cell1 - 1`, `c2 = cell2` (`.Lgen`), `++c1` and `labc1 = lab[c1]`
(`.Lin`), the membership test of `labc1` (`.Lhave`), and for `labc1` out of the row, with
`r = c2 - c1`: the 4-element back-out chunk (`r ≥ 3`: test `lab[c2]`, `lab[c2-1]`,
`lab[c2-2]` together; if all are out, commit four steps of the C loop, or three and the
end of the cell at `.Lt3` if `r = 3`), the tails `.Ltail`/`.Lt1`/`.Lt0` for `r < 3`, the
one-step swap `.Lone1` (which keeps the new `lab[c1]` in `ecx`), and the split test after
the loop. `c2` can reach `cell1 - 1`, so it is kept as an `Int` (`r9 = ofInt c2`) at the
exits.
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

omit [Kraken.WellFormedLayout triv] in
theorem cf64 (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  by_cases h : a.toNat < b.toNat
  · have : ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 : Nat) = 2 ^ 64 - b.toNat + a.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [h, decide_true, bne_iff_ne, ne_eq]
    omega
  · have : ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 : Nat) = a.toNat - b.toNat := by
      rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_false, bne_eq_false_iff_eq]
    omega

omit [Kraken.WellFormedLayout triv] in
theorem addr_m4 (P : BitVec 64) (c : Nat) (h1 : 1 ≤ c) :
    P + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (-4 : Int64).toInt = P + BitVec.ofNat 64 (4 * (c - 1)) := by
  rw [show BitVec.ofInt 64 (-4 : Int64).toInt = 0#64 - 4#64 by rw [show (-4 : Int64).toInt = -4 by rfl]; rfl]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

omit [Kraken.WellFormedLayout triv] in
theorem addr_m8 (P : BitVec 64) (c : Nat) (h1 : 2 ≤ c) :
    P + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (-8 : Int64).toInt = P + BitVec.ofNat 64 (4 * (c - 2)) := by
  rw [show BitVec.ofInt 64 (-8 : Int64).toInt = 0#64 - 8#64 by rw [show (-8 : Int64).toInt = -8 by rfl]; rfl]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

omit [Kraken.WellFormedLayout triv] in
theorem addr_m12 (P : BitVec 64) (c : Nat) (h1 : 3 ≤ c) :
    P + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (-12 : Int64).toInt = P + BitVec.ofNat 64 (4 * (c - 3)) := by
  rw [show BitVec.ofInt 64 (-12 : Int64).toInt = 0#64 - 12#64 by rw [show (-12 : Int64).toInt = -12 by rfl]; rfl]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 3 := ⟨c - 3, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

omit [Kraken.WellFormedLayout triv] in
theorem ofNat_subk (c k : Nat) : BitVec.ofNat 64 c - BitVec.ofNat 64 k = BitVec.ofInt 64 ((c : Int) - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

omit [Kraken.WellFormedLayout triv] in
theorem ofNat_add64 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

omit [Kraken.WellFormedLayout triv] in
theorem add_m1 (w : BitVec 64) : w + BitVec.ofInt 64 (Int64.toInt (-1)) = w - 1 := by
  rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = -1 by rw [show (-1 : Int64).toInt = -1 by rfl]; rfl,
    BitVec.sub_eq_add_neg]

/-! ## Entry and `.Lin` -/

set_option maxRecDepth 20000 in
/-- Instructions 54-55 (`.Lgen`): `c1 = cell1 - 1` (incremented at `.Lin`), `c2 = cell2`. -/
theorem blk_gen (s : MachineData) (X : BitVec 64) (hr8 : s.regs.r8.toBitVec = X) :
    At 53 s (Post 56 { s.regs with rbp := .ofBitVec (X - 1), r9 := s.regs.r14 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hr8, add_m1]
      sym =>
        kstep 1
        tactic =>
          knorm []
          kfin

/-- Instructions 57-59 (`.Lin`): `++c1`; leave the loop (`.Lparted`) if `c1 > c2`. -/
theorem blk_in (s : MachineData) (c1 : Nat) (c2 : Int) (h1 : c1 < 2 ^ 62) (h2 : -2 ^ 62 ≤ c2)
    (h2' : c2 < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1 - 1#64) (hr9 : s.regs.r9.toBitVec = BitVec.ofInt 64 c2) :
    At 56 s (Post (if c2 < (c1 : Int) then 148 else 60)
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 c1) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 c1 - 1#64 + 1#64 = BitVec.ofNat 64 c1 := BitVec.sub_add_cancel _ _
  have e' : BitVec.ofNat 64 c1 - 1#64 + 1 = BitVec.ofNat 64 c1 := BitVec.sub_add_cancel _ _
  sym =>
    kstep 3
    tactic =>
      knorm [hrbp, hr9, e, e']
      rw [g64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofInt64 _ (by omega) (by omega)]
      by_cases h : c2 < (c1 : Int)
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 60: `labc1 = lab[c1]`. -/
theorem blk_lload (s : MachineData) (LAB : BitVec 64) (c1 : Nat) (x : BitVec 32)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hld : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4 = some (x.toNat : Int)) :
    At 60 s (Post 61 { s.regs with rcx := .ofBitVec (x.setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hrbp]; exact kread hld
    kstep 0
    tactic =>
      knorm [ofInt_toNat32]
      kfin

/-! ## `.Lhave`: the membership test and the size of the back part -/

set_option maxRecDepth 20000 in
/-- Instructions 62-65 (`.Lhave`): the sign of `r15` is `labc1 ∈ gptr`. -/
theorem blk_have (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.rcx.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 61 s (Post 66
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v / 64)), r15 := .ofBitVec (w <<< (v % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Kraken.Effects.All]
      intro af
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12]; exact kread hw
        kstep 1
        tactic =>
          have hn : s.regs.rcx.toNat = v := by
            rw [← UInt64.toNat_toBitVec, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12, and63 v (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 66-67: `++c1` (`.Lin`) if `labc1 ∈ gptr`. -/
theorem blk_hsgn (s : MachineData) (z : BitVec 64) (hreg : s.regs.r15.toBitVec = z) :
    At 66 s (Post (if z.msb then 56 else 68) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hreg, BitVec.and_self]
          cases h : z.msb
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true]
            kfin
          · simp only [↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true, Bool.false_eq_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 75-78: the sign of `r15` is `y1 ∈ gptr`. -/
theorem blk_cbit1 (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.rdx.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 75 s (Post 79
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v / 64)), r15 := .ofBitVec (w <<< (v % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Kraken.Effects.All]
      intro af
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12]; exact kread hw
        kstep 1
        tactic =>
          have hn : s.regs.rdx.toNat = v := by
            rw [← UInt64.toNat_toBitVec, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12, and63 v (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 79-82: the sign of `rax` is `y2 ∈ gptr`. -/
theorem blk_cbit2 (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.rsi.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 79 s (Post 83
      { s.regs with rax := .ofBitVec (w <<< (v % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Kraken.Effects.All]
      intro af
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12]; exact kread hw
        kstep 1
        tactic =>
          have hn : s.regs.rsi.toNat = v := by
            rw [← UInt64.toNat_toBitVec, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12, and63 v (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instruction 83: `r15 |= rax`. -/
theorem blk_cor2 (s : MachineData) (a b : BitVec 64) (hr15 : s.regs.r15.toBitVec = a)
    (hrax : s.regs.rax.toBitVec = b) :
    At 83 s (Post 84 { s.regs with r15 := .ofBitVec (a ||| b) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hr15, hrax]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 84-87: the sign of `rax` is `y3 ∈ gptr`. -/
theorem blk_cbit3 (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.r13.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 84 s (Post 88
      { s.regs with rax := .ofBitVec (w <<< (v % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Kraken.Effects.All]
      intro af
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12]; exact kread hw
        kstep 1
        tactic =>
          have hn : s.regs.r13.toNat = v := by
            rw [← UInt64.toNat_toBitVec, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12, and63 v (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 88-89: one step (`.Lone1`) unless `y1, y2, y3` are all out. -/
theorem blk_cor3 (s : MachineData) (a b : BitVec 64) (hr15 : s.regs.r15.toBitVec = a)
    (hrax : s.regs.rax.toBitVec = b) :
    At 88 s (Post (if (a ||| b).msb then 141 else 90) { s.regs with r15 := .ofBitVec (a ||| b) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, hrax]
          cases h : (a ||| b).msb
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [↓reduceIte, Kraken.Effects.All]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 112-115: the sign of `r15` is `y1 ∈ gptr`. -/
theorem blk_t2bit1 (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.rdx.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 112 s (Post 116
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v / 64)), r15 := .ofBitVec (w <<< (v % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Kraken.Effects.All]
      intro af
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12]; exact kread hw
        kstep 1
        tactic =>
          have hn : s.regs.rdx.toNat = v := by
            rw [← UInt64.toNat_toBitVec, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12, and63 v (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 116-119: the sign of `rax` is `y2 ∈ gptr`. -/
theorem blk_t2bit2 (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.rsi.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 116 s (Post 120
      { s.regs with rax := .ofBitVec (w <<< (v % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Kraken.Effects.All]
      intro af
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12]; exact kread hw
        kstep 1
        tactic =>
          have hn : s.regs.rsi.toNat = v := by
            rw [← UInt64.toNat_toBitVec, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12, and63 v (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 120-121: one step (`.Lone1`) unless `y1, y2` are both out. -/
theorem blk_t2or (s : MachineData) (a b : BitVec 64) (hr15 : s.regs.r15.toBitVec = a)
    (hrax : s.regs.rax.toBitVec = b) :
    At 120 s (Post (if (a ||| b).msb then 141 else 122) { s.regs with r15 := .ofBitVec (a ||| b) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, hrax]
          cases h : (a ||| b).msb
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [↓reduceIte, Kraken.Effects.All]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 128-131 (`.Lt1`): the sign of `r15` is `y1 ∈ gptr`. -/
theorem blk_t1bit (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.rdx.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 127 s (Post 132
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v / 64)), r15 := .ofBitVec (w <<< (v % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Kraken.Effects.All]
      intro af
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12]; exact kread hw
        kstep 1
        tactic =>
          have hn : s.regs.rdx.toNat = v := by
            rw [← UInt64.toNat_toBitVec, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12, and63 v (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 132-133: one step (`.Lone1`) if `y1 ∈ gptr`. -/
theorem blk_t1sgn (s : MachineData) (z : BitVec 64) (hreg : s.regs.r15.toBitVec = z) :
    At 132 s (Post (if z.msb then 141 else 134) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hreg, BitVec.and_self]
          cases h : z.msb
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true]
            kfin
          · simp only [↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true, Bool.false_eq_true]
            kfin

/-- Instructions 68-71: `r = c2 - c1`; the tails (`.Ltail`) if `r < 3`. -/
theorem blk_r (s : MachineData) (c1 c2 : Nat) (h : c1 ≤ c2) (h2 : c2 < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) :
    At 68 s (Post (if c2 - c1 < 3 then 105 else 72) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c2 - c1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrbp, hr9, sub_ofNat64 c2 c1 h (by omega), show BitVec.ofInt 64 (3 : Int64).toInt = 3#64 by rw [show (3 : Int64).toInt = 3 by rfl]; rfl,
            cf64]
          rw [show (BitVec.ofNat 64 (c2 - c1)).toNat = c2 - c1 by rw [BitVec.toNat_ofNat]; omega,
            show (3#64).toNat = 3 from rfl]
          by_cases hr : c2 - c1 < 3
          · simp only [hr, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [hr, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-! ## The chunk (`r ≥ 3`) -/

/-- Instructions 72-74: `y1 = lab[c2]`, `y2 = lab[c2-1]`, `y3 = lab[c2-2]`. -/
theorem blk_cload (s : MachineData) (LAB : BitVec 64) (c2 : Nat) (y1 y2 y3 : BitVec 32) (h : 2 ≤ c2)
    (hr10 : s.regs.r10.toBitVec = LAB) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2)
    (h1 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 = some (y1.toNat : Int))
    (h2 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * (c2 - 1))) 4 = some (y2.toNat : Int))
    (h3 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * (c2 - 2))) 4 = some (y3.toNat : Int)) :
    At 72 s (Post 75
      { s.regs with
          rdx := .ofBitVec (y1.setWidth 64), rsi := .ofBitVec (y2.setWidth 64), r13 := .ofBitVec (y3.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr9]; exact kread h1
    kstep 1
    case hread => tactic => knorm [hr10, hr9, addr_m4 LAB c2 (by omega)]; exact kread h2
    kstep 1
    case hread => tactic => knorm [hr10, hr9, addr_m8 LAB c2 (by omega)]; exact kread h3
    kstep 0
    tactic =>
      knorm [ofInt_toNat32]
      kfin

/-- The memory after the chunk's first three stores: `lab[c2] = labc1`, `lab[c2-1] = y1`,
    `lab[c2-2] = y2`. -/
def chunkMem (m : DataMem) (LAB : BitVec 64) (c2 : Nat) (x y1 y2 : BitVec 32) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt m (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt)
    (LAB + BitVec.ofNat 64 (4 * (c2 - 1))) 4 y1.toInt) (LAB + BitVec.ofNat 64 (4 * (c2 - 2))) 4 y2.toInt

/-- Instructions 90-95: all of `y1, y2, y3` are out: `lab[c2] = labc1`, `lab[c2-1] = y1`,
    `lab[c2-2] = y2`; `.Lt3` if `c2 = c1 + 3`. -/
theorem blk_cst (s : MachineData) (LAB : BitVec 64) (c1 c2 : Nat) (x y1 y2 : BitVec 32) (h : c1 + 3 ≤ c2)
    (h2 : c2 < 2 ^ 62)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hrcx : s.regs.rcx.toBitVec = x.setWidth 64)
    (hrdx : s.regs.rdx.toBitVec = y1.setWidth 64) (hrsi : s.regs.rsi.toBitVec = y2.setWidth 64)
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt)
      (LAB + BitVec.ofNat 64 (4 * (c2 - 1))) 4).isSome)
    (hm3 : (Mem.loadInt (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt)
      (LAB + BitVec.ofNat 64 (4 * (c2 - 1))) 4 y1.toInt) (LAB + BitVec.ofNat 64 (4 * (c2 - 2))) 4).isSome) :
    At 90 s (Post (if c2 = c1 + 3 then 101 else 96) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c1 + 3)) }
      s.zmms (chunkMem s.dmem LAB c2 x y1 y2) s.df) := by
  unfold At chunkMem
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hr9]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr10, hr9, hrcx, sw32_64', addr_m4 LAB c2 (by omega)]; exact hm2
    kstep 1
    case mapped => tactic =>
      knorm [hr10, hr9, hrcx, hrdx, sw32_64', addr_m4 LAB c2 (by omega), addr_m8 LAB c2 (by omega)]; exact hm3
    kstep 2
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr10, hr9, hrbp, hrcx, hrdx, hrsi, sw32_64', addr_m4 LAB c2 (by omega), addr_m8 LAB c2 (by omega),
            show BitVec.ofInt 64 (3 : Int64).toInt = 3#64 by rw [show (3 : Int64).toInt = 3 by rfl]; rfl, ofNat_add64,
            beq_sub64' c2 (c1 + 3) (by omega) (by omega)]
          by_cases he : c2 = c1 + 3
          · simp only [he, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [he, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 96-100: `r ≥ 4`: `y4 = lab[c2-3]`, `lab[c2-3] = y3`, `lab[c1] = y4`, `c2 -= 4`;
    back to `.Lhave` with `labc1 = y4`. -/
theorem blk_c4 (s : MachineData) (LAB : BitVec 64) (c1 c2 : Nat) (y3 y4 : BitVec 32) (h : 4 ≤ c2)
    (h2 : c2 < 2 ^ 62)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hr13 : s.regs.r13.toBitVec = y3.setWidth 64)
    (hld : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * (c2 - 3))) 4 = some (y4.toNat : Int))
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * (c2 - 3))) 4 y3.toInt)
      (LAB + BitVec.ofNat 64 (4 * c1)) 4).isSome) :
    At 96 s (Post 61 { s.regs with rcx := .ofBitVec (y4.setWidth 64), r9 := .ofBitVec (BitVec.ofNat 64 (c2 - 4)) }
      s.zmms (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * (c2 - 3))) 4 y3.toInt)
        (LAB + BitVec.ofNat 64 (4 * c1)) 4 y4.toInt) s.df) := by
  unfold At
  have e4 : BitVec.ofNat 64 c2 - 4#64 = BitVec.ofNat 64 (c2 - 4) := sub_ofNat64 c2 4 h (by omega)
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr9, addr_m12 LAB c2 (by omega)]; exact kread hld
    kstep 1
    case mapped => tactic => knorm [hr10, hr9, addr_m12 LAB c2 (by omega)]; rw [hld]; rfl
    kstep 1
    case mapped => tactic =>
      knorm [hr10, hr9, hr13, hrbp, sw32_64', addr_m12 LAB c2 (by omega), ofInt_toNat32]; exact hm2
    kstep 2
    tactic =>
      knorm [hr10, hr9, hr13, hrbp, sw32_64', addr_m12 LAB c2 (by omega), ofInt_toNat32,
        show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by rw [show (4 : Int64).toInt = 4 by rfl]; rfl, e4]
      kfin

/-- Instructions 102-104 (`.Lt3`): `r = 3`: `lab[c1] = y3`, `c2 -= 4`; the cell is parted. -/
theorem blk_t3 (s : MachineData) (LAB : BitVec 64) (c1 c2 : Nat) (y3 : BitVec 32)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hr13 : s.regs.r13.toBitVec = y3.setWidth 64)
    (hm : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4).isSome) :
    At 101 s (Post 148 { s.regs with r9 := .ofBitVec (BitVec.ofInt 64 ((c2 : Int) - 4)) }
      s.zmms (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4 y3.toInt) s.df) := by
  unfold At
  have e4 : BitVec.ofNat 64 c2 - 4#64 = BitVec.ofInt 64 ((c2 : Int) - 4) := ofNat_subk c2 4
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hrbp]; exact hm
    kstep 2
    tactic =>
      knorm [hr10, hr9, hr13, hrbp, sw32_64', show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by rw [show (4 : Int64).toInt = 4 by rfl]; rfl, e4]
      kfin

/-! ## The tails (`r < 3`) -/

/-- Instructions 106-107 (`.Ltail`): `.Lt0` if `r = 0`. -/
theorem blk_tail (s : MachineData) (r : Nat) (hr : r < 2 ^ 62) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 r) :
    At 105 s (Post (if r = 0 then 138 else 108) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, BitVec.and_self]
          by_cases h : r = 0
          · subst h
            simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte, Kraken.Effects.All]
            kfin
          · have : (BitVec.ofNat 64 r == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro e
              have := congrArg BitVec.toNat e; simp at this; omega
            simp only [this, h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 108-110: `y1 = lab[c2]`; `.Lt1` if `r = 1`. -/
theorem blk_t1test (s : MachineData) (LAB : BitVec 64) (c2 r : Nat) (y1 : BitVec 32) (hr : r < 2 ^ 62)
    (hr10 : s.regs.r10.toBitVec = LAB) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 r)
    (h1 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 = some (y1.toNat : Int)) :
    At 108 s (Post (if r = 1 then 127 else 111) { s.regs with rdx := .ofBitVec (y1.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr9]; exact kread h1
    kstep 1
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrax, ofInt_toNat32, show BitVec.ofInt 64 (1 : Int64).toInt = 1#64 by rw [show (1 : Int64).toInt = 1 by rfl]; rfl,
            beq_sub64' r 1 (by omega) (by omega)]
          by_cases h : r = 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instruction 111: `r = 2`: `y2 = lab[c2-1]`. -/
theorem blk_t2load (s : MachineData) (LAB : BitVec 64) (c2 : Nat) (y2 : BitVec 32) (h : 1 ≤ c2)
    (hr10 : s.regs.r10.toBitVec = LAB) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2)
    (h2 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * (c2 - 1))) 4 = some (y2.toNat : Int)) :
    At 111 s (Post 112 { s.regs with rsi := .ofBitVec (y2.setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr9, addr_m4 LAB c2 h]; exact kread h2
    kstep 0
    tactic =>
      knorm [ofInt_toNat32]
      kfin

/-- Instructions 122-126: `r = 2`, both out: `lab[c2] = labc1`, `lab[c2-1] = y1`, `lab[c1] = y2`,
    `c2 -= 3`; the cell is parted. -/
theorem blk_t2st (s : MachineData) (LAB : BitVec 64) (c1 c2 : Nat) (x y1 y2 : BitVec 32) (h : 1 ≤ c2)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hrcx : s.regs.rcx.toBitVec = x.setWidth 64)
    (hrdx : s.regs.rdx.toBitVec = y1.setWidth 64) (hrsi : s.regs.rsi.toBitVec = y2.setWidth 64)
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt)
      (LAB + BitVec.ofNat 64 (4 * (c2 - 1))) 4).isSome)
    (hm3 : (Mem.loadInt (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt)
      (LAB + BitVec.ofNat 64 (4 * (c2 - 1))) 4 y1.toInt) (LAB + BitVec.ofNat 64 (4 * c1)) 4).isSome) :
    At 122 s (Post 148 { s.regs with r9 := .ofBitVec (BitVec.ofInt 64 ((c2 : Int) - 3)) } s.zmms
      (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt)
        (LAB + BitVec.ofNat 64 (4 * (c2 - 1))) 4 y1.toInt) (LAB + BitVec.ofNat 64 (4 * c1)) 4 y2.toInt) s.df) := by
  unfold At
  have e3 : BitVec.ofNat 64 c2 - 3#64 = BitVec.ofInt 64 ((c2 : Int) - 3) := ofNat_subk c2 3
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hr9]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr10, hr9, hrcx, sw32_64', addr_m4 LAB c2 h]; exact hm2
    kstep 1
    case mapped => tactic => knorm [hr10, hr9, hrbp, hrcx, hrdx, sw32_64', addr_m4 LAB c2 h]; exact hm3
    kstep 2
    tactic =>
      knorm [hr10, hr9, hrbp, hrcx, hrdx, hrsi, sw32_64', addr_m4 LAB c2 h,
        show BitVec.ofInt 64 (3 : Int64).toInt = 3#64 by rw [show (3 : Int64).toInt = 3 by rfl]; rfl, e3]
      kfin

/-- Instructions 134-137: `r = 1`, `y1` out: `lab[c2] = labc1`, `lab[c1] = y1`, `c2 -= 2`; the
    cell is parted. -/
theorem blk_t1st (s : MachineData) (LAB : BitVec 64) (c1 c2 : Nat) (x y1 : BitVec 32)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hrcx : s.regs.rcx.toBitVec = x.setWidth 64)
    (hrdx : s.regs.rdx.toBitVec = y1.setWidth 64)
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt)
      (LAB + BitVec.ofNat 64 (4 * c1)) 4).isSome) :
    At 134 s (Post 148 { s.regs with r9 := .ofBitVec (BitVec.ofInt 64 ((c2 : Int) - 2)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt)
        (LAB + BitVec.ofNat 64 (4 * c1)) 4 y1.toInt) s.df) := by
  unfold At
  have e2 : BitVec.ofNat 64 c2 - 2#64 = BitVec.ofInt 64 ((c2 : Int) - 2) := ofNat_subk c2 2
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hr9]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr10, hr9, hrbp, hrcx, sw32_64']; exact hm2
    kstep 2
    tactic =>
      knorm [hr10, hr9, hrbp, hrcx, hrdx, sw32_64', show BitVec.ofInt 64 (2 : Int64).toInt = 2#64 by rw [show (2 : Int64).toInt = 2 by rfl]; rfl, e2]
      kfin

/-- Instructions 139-140 (`.Lt0`): `r = 0`: one step that leaves `lab` as it is, `--c2`; the
    cell is parted. -/
theorem blk_t0 (s : MachineData) (c2 : Nat) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) :
    At 138 s (Post 148 { s.regs with r9 := .ofBitVec (BitVec.ofInt 64 ((c2 : Int) - 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 c2 - 1#64 = BitVec.ofInt 64 ((c2 : Int) - 1) := ofNat_subk c2 1
  have e' : BitVec.ofNat 64 c2 - 1 = BitVec.ofInt 64 ((c2 : Int) - 1) := e
  sym =>
    kstep 2
    tactic =>
      knorm [hr9, e, e']
      kfin

/-- Instructions 142-147 (`.Lone1`): one step of the C loop with `y = lab[c2]` in `edx`:
    `lab[c1] = y`, `lab[c2] = labc1`, `--c2`, `labc1 = y`; back to `.Lhave` if `c1 ≤ c2`. -/
theorem blk_one1 (s : MachineData) (LAB : BitVec 64) (c1 c2 : Nat) (x y : BitVec 32)
    (h1 : c1 < 2 ^ 62) (h2 : c2 < 2 ^ 62)
    (hr10 : s.regs.r10.toBitVec = LAB) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 c2) (hrcx : s.regs.rcx.toBitVec = x.setWidth 64)
    (hrdx : s.regs.rdx.toBitVec = y.setWidth 64)
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4 y.toInt)
      (LAB + BitVec.ofNat 64 (4 * c2)) 4).isSome) :
    At 141 s (Post (if (c1 : Int) ≤ (c2 : Int) - 1 then 61 else 148)
      { s.regs with rcx := .ofBitVec (y.setWidth 64), r9 := .ofBitVec (BitVec.ofInt 64 ((c2 : Int) - 1)) }
      s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c1)) 4 y.toInt)
        (LAB + BitVec.ofNat 64 (4 * c2)) 4 x.toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 c2 - 1#64 = BitVec.ofInt 64 ((c2 : Int) - 1) := ofNat_subk c2 1
  have e' : BitVec.ofNat 64 c2 - 1 = BitVec.ofInt 64 ((c2 : Int) - 1) := e
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hrbp]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr10, hrbp, hr9, hrdx, sw32_64']; exact hm2
    kstep 4
    tactic =>
      knorm [hr10, hrbp, hr9, hrcx, hrdx, sw32_64', e, e']
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega),
        toInt_ofInt64 ((c2 : Int) - 1) (by omega) (by omega)]
      by_cases h : (c1 : Int) ≤ (c2 : Int) - 1
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-! ## After the loop -/

/-- Instructions 149-150 (`.Lparted`): no split if `c2 < cell1`. -/
theorem blk_parted (s : MachineData) (cell1 : Nat) (c2 : Int) (h1 : cell1 < 2 ^ 62) (h2 : -2 ^ 62 ≤ c2)
    (h2' : c2 < 2 ^ 62)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hr9 : s.regs.r9.toBitVec = BitVec.ofInt 64 c2) :
    At 148 s (Post (if c2 < (cell1 : Int) then 205 else 151) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 151-152: no split if `c1 > cell2`. -/
theorem blk_parted2 (s : MachineData) (c1 cell2 : Nat) (h1 : c1 < 2 ^ 62) (h2 : cell2 < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c1) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 cell2) :
    At 151 s (Post (if cell2 < c1 then 205 else 153) s.regs s.zmms s.dmem s.df) := by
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
