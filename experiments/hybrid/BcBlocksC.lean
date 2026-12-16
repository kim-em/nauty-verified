import BcBlocksB

/-!
# Blocks of `bestcell_core`: the pair path

Instructions 98-160: the two members `a = lab[s]`, `b = lab[s + 1]` of a two-element cell, their
words `SETWD` and masks `NV_BIT` (by `shr %cl`), the row loops `.Lpair2` (different words)
and `.Lpair1` (one word), and `bucket[v2] += c2` with the step to the next `v2`.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineCells

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem ushr6 (a : Nat) (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).ushiftRight 6 = BitVec.ofNat 64 (a / 64) := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a) >>> 6).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

theorem cnt6' (c : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 c)).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]

theorem bit_eq' (c : Nat) : bit c = (9223372036854775808#64).ushiftRight (c % 64) := rfl

theorem bit_eq0' (c : Nat) (h : c % 64 = 0) : bit c = 9223372036854775808#64 := by
  rw [bit_eq', h]; rfl

theorem beq_sub64' (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

variable [Kraken.WellFormedLayout bc]

/-- Instructions 98-106: `a = lab[s]`, `b = lab[s + 1]`, their words and word addresses. -/
theorem blk_pairA (s : MachineData) (A LAB G : BitVec 64) (i a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr13 : s.regs.r13.toBitVec = G)
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (LAB.toNat : Int))
    (hla : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 a).toNat : Int))
    (hlb : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * (i + 1))) 4 = some ((BitVec.ofNat 32 b).toNat : Int)) :
    At 98 s (Post 107
      { s.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 (b / 64)), rbx := .ofBitVec (BitVec.ofNat 64 a),
          rbp := .ofBitVec (BitVec.ofNat 64 b), rax := .ofBitVec (BitVec.ofNat 64 (a / 64)),
          rsi := .ofBitVec (G + BitVec.ofNat 64 (8 * (a / 64))),
          r11 := .ofBitVec (G + BitVec.ofNat 64 (8 * (b / 64))) }
      s.zmms s.dmem s.df) := by
  unfold At
  have ea : LAB + BitVec.ofNat 64 (4 * i) + 4#64 = LAB + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    case hread => tactic => knorm [hrax]; exact kread hla
    kstep 1
    case hread => tactic =>
      knorm [hrax, show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide, ea]
      exact kread hlb
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 2
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          intro f3 f4
          sym =>
            kstep 2
            tactic =>
              knorm [ofInt_toNat32, signExtend_ofNat a ha, signExtend_ofNat b hb, hr13, ushr6 a (by omega),
                ushr6 b (by omega)]
              kfin


/-- Instructions 107-109: `ma = NV_BIT(a)` in `rbx`, by `shr %cl`. -/
theorem blk_shrA (s : MachineData) (a : Nat) (ha : a < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 a) :
    At 107 s (Post 110 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 a), rbx := .ofBitVec (bit a) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrbx, sw_ofNat, setWidth_ofNat' a (by omega), cnt6' a]
      have hlt : a % 64 < 64 := Nat.mod_lt _ (by decide)
      by_cases h0 : a % 64 = 0
      · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
        rw [← bit_eq0' a h0]
        kfin
      · simp only [show (a % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : a % 64 = 1
            · simp only [show (a % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic =>
                  knorm [← bit_eq' a]
                  kfin
            · simp only [show (a % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic =>
                  knorm [← bit_eq' a]
                  kfin

/-- Instructions 110-112: `mb = NV_BIT(b)` in `rbp`, by `shr %cl`. -/
theorem blk_shrB (s : MachineData) (a : Nat) (ha : a < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 a) :
    At 110 s (Post 113 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 a), rbp := .ofBitVec (bit a) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrbp, sw_ofNat, setWidth_ofNat' a (by omega), cnt6' a]
      have hlt : a % 64 < 64 := Nat.mod_lt _ (by decide)
      by_cases h0 : a % 64 = 0
      · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
        rw [← bit_eq0' a h0]
        kfin
      · simp only [show (a % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : a % 64 = 1
            · simp only [show (a % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic =>
                  knorm [← bit_eq' a]
                  kfin
            · simp only [show (a % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic =>
                  knorm [← bit_eq' a]
                  kfin

/-- Instructions 113-118: `c2 = 0`, `k = -v2`, `rax = xmm8` (the pair rows' flag); the one-word path if
    `SETWD(a) = SETWD(b)`. -/
theorem blk_pairC (s : MachineData) (v wa wb : Nat) (hwa : wa < 2 ^ 62) (hwb : wb < 2 ^ 62)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 v) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 wa)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 wb) :
    At 113 s (Post (if wa = wb then 136 else 119)
      { s.regs with
          r15 := .ofBitVec 0, rcx := .ofBitVec (-BitVec.ofNat 64 v),
          rax := .ofBitVec ((BitVec.ofNat 128 s.zmms.zmm8.toNat).setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 6
    tactic =>
      knorm [hr8, hrax, hrdx, BitVec.xor_self, BitVec.setWidth_zero, beq_sub64' wb wa (by omega) (by omega)]
      by_cases h : wa = wb
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [show ¬ wb = wa from fun e => h e.symm, h, decide_false, ↓reduceIte, Kraken.Effects.All,
          Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 119-120: the branch form `.Lq2` if `xmm8 < 0`. -/
theorem blk_sel2 (s : MachineData) (x : BitVec 64) (hrax : s.regs.rax.toBitVec = x) :
    At 119 s (Post (if x.msb then 161 else 121) s.regs s.zmms s.dmem s.df) := by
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
          cases h : x.msb
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true]
            kfin
          · simp only [↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true, Bool.false_eq_true]
            kfin

/-- Instructions 122-134 (`.Lpair2`): the row `x = workperm[nnt + v1]` (at `r10 + 4k`),
    `d = popcount(row[SETWD(a)] & ma) ^ popcount(row[SETWD(b)] & mb)`, `bucket[v1] += d` (at
    `r14 + 4k`), `c2 += d`, `++k`; continue while `k ≠ 0`. -/
theorem blk_p2 (s : MachineData) (R10 R14 PA PB MA MB K : BitVec 64) (wa wb : BitVec 64) (y : BitVec 32)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hr11 : s.regs.r11.toBitVec = PB) (hrbx : s.regs.rbx.toBitVec = MA)
    (hrbp : s.regs.rbp.toBitVec = MB) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int))
    (hwb : Mem.loadInt s.dmem (PB + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wb.toNat : Int))
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    let d := (wa &&& MA).cpop.setWidth 32 ^^^ (wb &&& MB).cpop.setWidth 32
    At 121 s (Post (if K + 1 = 0#64 then 135 else 121)
      { s.regs with
          rax := .ofBitVec (wb &&& MB).cpop, rcx := .ofBitVec (K + 1), rdx := .ofBitVec (d.setWidth 64),
          r15 := .ofBitVec ((d + s.regs.r15.toBitVec.setWidth 32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (d + y).toInt) s.df) := by
  intro d
  unfold At
  have hmr : BitVec.ofNat 64 ((BitVec.ofNat 64 m).toNat * (BitVec.ofNat 64 r).toNat) =
      BitVec.ofNat 64 (r * m) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mul_comm]
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hrcx]; exact kread hx
    kstep 1
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat r hr, hr12, hmr]
      sym =>
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hwa
        kstep 3
        case hread => tactic => knorm [hr11]; exact kread hwb
        kstep 2
        tactic =>
          knorm [hrbx, hrbp]
          sym =>
            kstep 2
            case hread => tactic => knorm [hr14, hrcx]; exact kread hy
            kstep 0
            case mapped => tactic => knorm [hr14, hrcx]; rw [hy]; rfl
            kstep 3
            tactic =>
              knorm [hrcx, hr14, sw32_64']
              by_cases h : K + 1 = 0#64
              · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                kfin
              · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                kfin

/-- Instruction 135: `jmp .Lpdone`. -/
theorem blk_j109 (s : MachineData) : At 135 s (Post 151 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

set_option maxRecDepth 20000 in
/-- Instructions 137-139: `M = ma ^ mb`; the branch form `.Lq1` if `xmm8 < 0`. -/
theorem blk_p1m (s : MachineData) (x : BitVec 64) (hrax : s.regs.rax.toBitVec = x) :
    At 136 s (Post (if x.msb then 215 else 140)
      { s.regs with rbx := .ofBitVec (s.regs.rbx.toBitVec ^^^ s.regs.rbp.toBitVec) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, BitVec.and_self]
          cases h : x.msb
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true]
            kfin
          · simp only [↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true, Bool.false_eq_true]
            kfin

/-- Instructions 141-150 (`.Lpair1`): the row `x = workperm[nnt + v1]`, `d = popcount(row[SETWD(a)] & M) & 1`,
    `bucket[v1] += d`, `c2 += d`, `++k`; continue while `k ≠ 0`. -/
theorem blk_p1 (s : MachineData) (R10 R14 PA MM K : BitVec 64) (wa : BitVec 64) (y : BitVec 32)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hrbx : s.regs.rbx.toBitVec = MM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int))
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    let d := (wa &&& MM).cpop.setWidth 32 &&& 1#32
    At 140 s (Post (if K + 1 = 0#64 then 151 else 140)
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (r * m)), rcx := .ofBitVec (K + 1), rdx := .ofBitVec (d.setWidth 64),
          r15 := .ofBitVec ((d + s.regs.r15.toBitVec.setWidth 32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (d + y).toInt) s.df) := by
  intro d
  unfold At
  have hmr : BitVec.ofNat 64 ((BitVec.ofNat 64 m).toNat * (BitVec.ofNat 64 r).toNat) =
      BitVec.ofNat 64 (r * m) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mul_comm]
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hrcx]; exact kread hx
    kstep 1
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat r hr, hr12, hmr]
      sym =>
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hwa
        kstep 2
        tactic =>
          knorm [hrbx]
          sym =>
            kstep 2
            case hread => tactic => knorm [hr14, hrcx]; exact kread hy
            kstep 0
            case mapped => tactic => knorm [hr14, hrcx]; rw [hy]; rfl
            kstep 3
            tactic =>
              knorm [hrcx, hr14, sw32_64']
              by_cases h : K + 1 = 0#64
              · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                kfin
              · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                kfin

/-- Instructions 152-160: `bucket[v2] += c2`, `xmm8 = 8 c2 - v2`, then `++v2`, `r10 += 4`, `r14 += 4`,
    back to the `v2` test. -/
theorem blk_pdone (s : MachineData) (R14 : BitVec 64) (y : BitVec 32) (hr14 : s.regs.r14.toBitVec = R14)
    (hy : Mem.loadInt s.dmem R14 4 = some (y.toNat : Int)) :
    At 151 s (Post 89
      { s.regs with
          r8 := .ofBitVec (s.regs.r8.toBitVec + 1#64), r10 := .ofBitVec (s.regs.r10.toBitVec + 4#64),
          r14 := .ofBitVec (R14 + 4#64),
          r15 := .ofBitVec (s.regs.r15.toBitVec <<< 3 - s.regs.r8.toBitVec) }
      { s.zmms with zmm8 := vx (s.regs.r15.toBitVec <<< 3 - s.regs.r8.toBitVec) }
      (Mem.storeInt s.dmem R14 4 (s.regs.r15.toBitVec.setWidth 32 + y).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14]; exact kread hy
    kstep 1
    tactic =>
      knorm [hr14]
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      sym =>
        kstep 0
        tactic =>
          simp only [↓reduceIte, ite_true]
          sym =>
            kstep 6
            tactic =>
              knorm [hr14]
              kfin

/-- Instructions 157-160: `++v2`, `r10 += 4`, `r14 += 4`, back to the `v2` test. -/
theorem blk_next (s : MachineData) :
    At 156 s (Post 89
      { s.regs with
          r8 := .ofBitVec (s.regs.r8.toBitVec + 1#64), r10 := .ofBitVec (s.regs.r10.toBitVec + 4#64),
          r14 := .ofBitVec (s.regs.r14.toBitVec + 4#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm []
      kfin

end NautyVerified.Hybrid.BcAsm
