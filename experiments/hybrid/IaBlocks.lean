import IaStep

/-!
# Blocks of `isautom_core`

Each lemma runs one straight-line block (up to its branch) and states the exact machine data it
ends in. Instruction numbers are positions in `iaProgram` (labels count). The shifts by `%cl`
(`blk_shr`, `blk_bC`) split on the count (`0`, `1`, other) for their flags; the
registers are the same in each case. Blocks with the same instructions at several places (the
phase 2 loops A and B, the bits loops) take the place as a parameter `K` with the allowed
`(K, T, ..)` listed in a disjunction. The labels in the comments are the asm's
(`asm/isautom_core.S`; `.Lcnt` 16, `.Lstart` 29, `.Lrow` 34, `.Lword` 60, `.Lbits` 63, `.Lnextw` 76,
`.Lnextrow` 84, `.Lw` 95, `.Lm` 106, `.Lmd` 119, `.LiA` 126, `.LnA` 132, `.LiB` 136, `.LnB` 145,
`.Lwnext` 149, `.LhA` 153, `.LbA` 157, `.LhB` 171, `.LbB` 175, `.Ltrue` 189, `.Lfalse` 192,
`.Lret` 194).
-/

namespace NautyVerified.Hybrid.IaAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem sw32_64' (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem toNat_ofNat64 (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem cnt6' (c : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 c)).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]

theorem ushr6 (a : Nat) (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).ushiftRight 6 = BitVec.ofNat 64 (a / 64) := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a) >>> 6).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

theorem shl8 (a : Nat) : BitVec.ofNat 64 a <<< 8 = BitVec.ofNat 64 (256 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem l64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb != ((a - b).toInt != x - y)) = decide (x < y) := by
  subst hx hy; exact l64 a b

variable [Kraken.WellFormedLayout ia]

/-- Hide the status flags behind a variable, so that `kstep` does not evaluate them. -/
theorem hide_flags {P : MachineState → Prop} {r : Reg64s} {z : RegZmms}
    {st : StatusFlags} {df : Bool} {m : DataMem} {pc : _root_.Int64}
    (h : ∀ S : StatusFlags, S = st → Eventually (step1 ia.toExecutable) P
      ⟨{regs := r, zmms := z, status := S, df := df, dmem := m}, pc⟩) :
    Eventually (step1 ia.toExecutable) P ⟨{regs := r, zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  h st rfl


theorem ushr2 (a : Nat) (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).ushiftRight 2 = BitVec.ofNat 64 (a / 4) := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a) >>> 2).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 20000 in
/-- Instructions 1-12: park `rbx, rbp, r12-r15` in `xmm0-5`; `m`, `n` sign-extended, `digraph` in
    `r13d`, the skip offset `r15 = n`; `digraph`? -/
theorem blk_entry (s : MachineData) (m n : Nat) (hm : m < 2 ^ 31) (hn : n < 2 ^ 31)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    At 0 s (Post (if s.regs.rdx.toBitVec.setWidth 32 = 0 then 13 else 29)
      { s.regs with
          r9 := .ofBitVec (BitVec.ofNat 64 m), r8 := .ofBitVec (BitVec.ofNat 64 n),
          r13 := .ofBitVec (s.regs.rdx.toBitVec.setWidth 32 |>.setWidth 64),
          r15 := .ofBitVec (BitVec.ofNat 64 n) }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec, zmm4 := vx s.regs.r14.toBitVec,
          zmm5 := vx s.regs.r15.toBitVec }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 12
    tactic =>
      knorm [hr8, hcx, signExtend_ofNat n hn, signExtend_ofNat m hm, sw32_64', BitVec.and_self]
      by_cases h : s.regs.rdx.toBitVec.setWidth 32 = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (s.regs.rdx.toBitVec.setWidth 32 == 0#32) = false from beq_eq_false_iff_ne.mpr h,
          Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 13-15: the budget `rdx = n / 4`, `i = 0`. -/
theorem blk_cnt0 (s : MachineData) (n : Nat) (hn : n < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) :
    At 13 s (Post 16
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (n / 4)), r12 := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        tactic =>
          knorm [hr8, BitVec.xor_self, BitVec.setWidth_zero, ushr2 n (by omega)]
          kfin

theorem beq0_64 (t : Nat) (ht : t < 2 ^ 64) : (BitVec.ofNat 64 t == 0#64) = decide (t = 0) := by
  by_cases h : t = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 t ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp at this; omega
    simp [h, this]

theorem beq_sub_ofNat (a b : Nat) (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [this, h]

theorem beq_sub2 (p i s : Nat) (hp : p < 2 ^ 62) (hi : i < 2 ^ 62) (hs : s < 2 ^ 62) :
    (BitVec.ofNat 64 p - BitVec.ofNat 64 i - BitVec.ofNat 64 s == 0#64) = decide ((p : Int) - i = s) := by
  by_cases h : (p : Int) - i = s
  · have : BitVec.ofNat 64 p - BitVec.ofNat 64 i - BitVec.ofNat 64 s = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    simp [this, h]
  · have : BitVec.ofNat 64 p - BitVec.ofNat 64 i - BitVec.ofNat 64 s ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_sub] at this; omega
    simp [this, h]

theorem msb_pred (b : Nat) (hb : b < 2 ^ 62) : (BitVec.ofNat 64 b - 1#64).msb = decide (b = 0) := by
  rw [BitVec.msb_eq_decide]
  simp [BitVec.toNat_sub]
  omega

theorem ge_ofNat (a b : Nat) (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).msb ==
      ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).toInt != (BitVec.ofNat 64 a).toInt - (BitVec.ofNat 64 b).toInt)) =
      decide (b ≤ a) := by
  rw [ge64, toInt_ofNat64 a (by omega), toInt_ofNat64 b (by omega)]
  simp

/-- Instructions 17-18 (`.Lcnt`) and 96-97 (`.Lw`): `r12 < n`? -/
theorem blk_c1 (K T F : Nat) (hK : (K = 16 ∧ T = 19 ∧ F = 27) ∨ (K = 95 ∧ T = 98 ∧ F = 189))
    (s : MachineData) (i n : Nat) (hi : i < 2 ^ 62) (hn : n < 2 ^ 62)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) :
    At K s (Post (if i < n then T else F) s.regs s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 2
    tactic =>
      knorm [hr12, hr8]
      rw [ge_ofNat i n hi hn]
      by_cases h : i < n
      · simp only [h, show decide (n ≤ i) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All]
        kfin
      · simp only [h, show decide (n ≤ i) = true by simp; omega, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 19-21: `perm[i] == i`? -/
theorem blk_c2 (s : MachineData) (PERM : BitVec 64) (i p : Nat) (hp : p < 2 ^ 31) (hi : i < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PERM) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hld : Mem.loadInt s.dmem (PERM + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 p).toNat : Int)) :
    At 19 s (Post (if p = i then 24 else 22) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 p) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr12]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr12, ofInt_toNat32, signExtend_ofNat p hp, beq_sub_ofNat p i (by omega) (by omega)]
      by_cases h : p = i
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin

theorem dec_ofNat (r : Nat) (hr : 1 ≤ r) : BitVec.ofNat 64 r - 1#64 = BitVec.ofNat 64 (r - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem dec_ofNat' (r : Nat) (hr : 1 ≤ r) : BitVec.ofNat 64 r - 1 = BitVec.ofNat 64 (r - 1) := dec_ofNat r hr

theorem dec_flags (r : Nat) (hr : 1 ≤ r) (hr' : r < 2 ^ 62) :
    (BitVec.ofNat 64 (r - 1)).msb = false ∧
      ((BitVec.ofNat 64 (r - 1)).toInt != (BitVec.ofNat 64 r).toInt - 1) = false := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.msb_eq_decide]; simp; omega
  · rw [toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]; simp; omega

set_option maxRecDepth 20000 in
/-- Instructions 22-23: `--budget` from a positive budget: on to `.Lcnt1`. -/
theorem blk_c3 (s : MachineData) (b : Nat) (hb : 1 ≤ b) (hb' : b < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 b) :
    At 22 s (Post 24 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (b - 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrdx, dec_ofNat b hb, dec_ofNat' b hb, dec_flags b hb hb']
      sym =>
        kstep 1
        tactic =>
          simp only [↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
          kfin

theorem dec_zero_msb : (18446744073709551615#64).msb = true := by decide

set_option maxRecDepth 20000 in
/-- Instructions 22-23: `--budget` from budget `0`: `4 k > n`, to `.Lstart`. -/
theorem blk_c3z (s : MachineData) (hrdx : s.regs.rdx.toBitVec = 0#64) :
    At 22 s (Post 29 { s.regs with rdx := .ofBitVec 18446744073709551615#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrdx]
      sym =>
        kstep 1
        tactic =>
          simp only [dec_zero_msb, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
          kfin

/-- Instructions 25-26 (`.Lcnt1`): `++i`. -/
theorem blk_c4 (s : MachineData) (i : Nat) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i) :
    At 24 s (Post 16 { s.regs with r12 := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 2
    tactic =>
      knorm [hr12, e, e']
      kfin

/-- Instruction 28 (`.Lsparse`): the skip offset `0`. -/
theorem blk_sp (s : MachineData) :
    At 27 s (Post 29 { s.regs with r15 := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 30-33 (`.Lstart`): `i = 0`, `pgend = g + m`; `0 < n`. -/
theorem blk_start (s : MachineData) (m n : Nat) (hn : n < 2 ^ 31) (hn0 : 0 < n)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) :
    At 29 s (Post 34
      { s.regs with r12 := .ofBitVec 0, rbp := .ofBitVec (s.regs.rdi.toBitVec + BitVec.ofNat 64 (8 * m)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm [hr8, hr9, BitVec.xor_self, BitVec.setWidth_zero]
      rw [ge64, toInt_ofNat64 n (by omega)]
      simp only [show decide ((n : Int) ≤ (0#64).toInt) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All]
      kfin

/-- Instructions 35-39 (`.Lrow`): `perm[i] - i` is the skip offset? -/
theorem blk_skip (s : MachineData) (PERM : BitVec 64) (i p sk : Nat) (hp : p < 2 ^ 31) (hi : i < 2 ^ 31)
    (hs : sk < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PERM) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 sk)
    (hld : Mem.loadInt s.dmem (PERM + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 p).toNat : Int)) :
    At 34 s (Post (if (p : Int) - i = sk then 84 else 40)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 p), rdx := .ofBitVec (BitVec.ofNat 64 p - BitVec.ofNat 64 i) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr12]; exact kread hld
    kstep 4
    tactic =>
      knorm [hr12, hr15, ofInt_toNat32, signExtend_ofNat p hp, beq_sub2 p i sk (by omega) (by omega) (by omega)]
      by_cases h : (p : Int) - i = sk
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 40-43: `pgp = g + m * perm[i]`; `digraph`? -/
theorem blk_row (s : MachineData) (G : BitVec 64) (dg : BitVec 32) (m p : Nat) (hp : p < 2 ^ 31)
    (hm : m < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = G) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m)
    (hr13 : s.regs.r13.toBitVec = dg.setWidth 64) :
    At 40 s (Post (if dg = 0 then 44 else 55)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (m * p)), r10 := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * p))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm [hrdi, hr9, hr13, hrax, sw32_64', BitVec.and_self,
        toNat_ofNat64 m (by omega), toNat_ofNat64 p (by omega)]
      by_cases h : dg = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (dg == 0#32) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin
/-- Instructions 44-51: `w = SETWD(i)`, `pw = perm + 64 w`, `k = w - m`, `cl = i`, the mask. -/
theorem blk_nd1 (s : MachineData) (PERM : BitVec 64) (i m : Nat) (hi : i < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PERM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m) :
    At 44 s (Post 52
      { s.regs with
          rbx := .ofBitVec (BitVec.ofNat 64 (i / 64) - BitVec.ofNat 64 m),
          r11 := .ofBitVec (PERM + BitVec.ofNat 64 (256 * (i / 64))),
          rcx := .ofBitVec (BitVec.ofNat 64 i), rax := .ofBitVec (9223372036854775807#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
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
            kstep 4
            tactic =>
              knorm [hrsi, hr12, hr9, ushr6 i (by omega), shl8, setWidth_ofNat i (by omega),
                setWidth_ofNat' i (by omega)]
              kfin

/-- Instructions 52, 114, 141: `x >> SETBT(i)` by `shr %cl` (`BITMASK(SETBT(i))`, `bit(jj)`). -/
theorem blk_shr (K T : Nat) (hK : (K = 52 ∧ T = 53) ∨ (K = 114 ∧ T = 115) ∨ (K = 141 ∧ T = 142))
    (s : MachineData) (i : Nat) (x : BitVec 64) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i)
    (hrax : s.regs.rax.toBitVec = x) :
    At K s (Post T { s.regs with rax := .ofBitVec (x >>> (i % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrax, cnt6']
      have hlt : i % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize i % 64 = c at *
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

/-- Instructions 53-54: `x = pg[w] & mask`, then to `.Lword`. -/
theorem blk_nd3 (s : MachineData) (B K : BitVec 64) (y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hrbx : s.regs.rbx.toBitVec = K)
    (hld : Mem.loadInt s.dmem (B + K * 8#64) 8 = some (y.toNat : Int)) :
    At 53 s (Post 60 { s.regs with rax := .ofBitVec (s.regs.rax.toBitVec &&& y) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbp, hrbx]; exact kread hld
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 56-59 (`.Ldig`, digraph): `k = -m`, `pw = perm`, `x = pg[0]`. -/
theorem blk_dig (s : MachineData) (B PERM : BitVec 64) (m : Nat) (y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m)
    (hrsi : s.regs.rsi.toBitVec = PERM)
    (hld : Mem.loadInt s.dmem (B + (-BitVec.ofNat 64 m) * 8#64) 8 = some (y.toNat : Int)) :
    At 55 s (Post 60
      { s.regs with
          rbx := .ofBitVec (-BitVec.ofNat 64 m), r11 := .ofBitVec PERM, rax := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    kstep 1
    case hread => tactic => knorm [hrbp, hr9]; exact kread hld
    kstep 0
    tactic =>
      knorm [hrsi, hr9]
      kfin

/-- Instructions 61-62 (`.Lword`): `x == 0`? -/
theorem blk_test (s : MachineData) (x : BitVec 64) (hrax : s.regs.rax.toBitVec = x) :
    At 60 s (Post (if x = 0 then 76 else 63) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, BitVec.and_self]
      by_cases h : x = 0
      · simp only [h, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (x == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All]
        kfin

theorem xor63 : ∀ c : Fin 64, BitVec.ofNat 64 c.val ^^^ 63#64 = BitVec.ofNat 64 (63 - c.val) := by decide

set_option maxRecDepth 20000 in
/-- Instructions 64-66 (`.Lbits`): `tzcnt x`, `x - 1` (to `r14`), `b = tzcnt x ^ 63`. `x` is nonzero
    (the `testq`/`je` before `.Lbits`), so `tzcnt x < 64`; the flags `tzcnt` leaves undefined are
    rewritten by the `xorq` (66) before the next flag read (`testq`/`jns`, 72-73). -/
theorem blk_bA (s : MachineData) (x : BitVec 64) (hx : x ≠ 0) (hrax : s.regs.rax.toBitVec = x) :
    At 63 s (Post 67
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (63 - x.ctz.toNat)), r14 := .ofBitVec (x - 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hcl' : x.ctz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.ctz_lt_iff_ne_zero.mpr hx
  obtain ⟨c, hcl, hcdef⟩ : ∃ c, c < 64 ∧ x.ctz = BitVec.ofNat 64 c := ⟨x.ctz.toNat, hcl', by simp⟩
  have hct : x.ctz.toNat = c := by rw [hcdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hct]
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, hcdef, xor63 ⟨c, hcl⟩]
      kfin
      all_goals (rw [BitVec.sub_eq_add_neg]; exact congrArg (x + ·) (by decide))

set_option maxRecDepth 20000 in
/-- Instructions 67-70: `posp = perm[64 w + b]`, `pgp[SETWD(posp)]`. -/
theorem blk_bB (s : MachineData) (PW GP y : BitVec 64) (c p : Nat) (hc : c < 64) (hp : p < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr11 : s.regs.r11.toBitVec = PW) (hr10 : s.regs.r10.toBitVec = GP)
    (hlp : Mem.loadInt s.dmem (PW + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 p).toNat : Int))
    (hly : Mem.loadInt s.dmem (GP + BitVec.ofNat 64 (8 * (p / 64))) 8 = some (y.toNat : Int)) :
    At 67 s (Post 71
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 p), rdx := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hrcx]; exact kread hlp
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hr10, ofInt_toNat32, signExtend_ofNat p hp, setWidth_ofNat p (by omega), ushr6 p (by omega)]
          exact kread hly
        kstep 0
        tactic =>
          knorm [hrcx, ofInt_toNat32, signExtend_ofNat p hp, setWidth_ofNat p (by omega),
            setWidth_ofNat' p (by omega), ushr6 p (by omega)]
          kfin

/-- Instructions 71, 164, 182: `pgp[SETWD(posp)] << SETBT(posp)` by `shl %cl`. -/
theorem blk_bC (K T : Nat) (hK : (K = 71 ∧ T = 72) ∨ (K = 164 ∧ T = 165) ∨ (K = 182 ∧ T = 183))
    (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrdx : s.regs.rdx.toBitVec = y) :
    At K s (Post T { s.regs with rdx := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrdx, cnt6']
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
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

set_option maxRecDepth 20000 in
/-- Instructions 72-73, 165-166, 183-184: `!ISELEMENT` (the sign bit clear) exits with `FALSE`. -/
theorem blk_bD (K T : Nat) (hK : (K = 72 ∧ T = 74) ∨ (K = 165 ∧ T = 167) ∨ (K = 183 ∧ T = 185))
    (s : MachineData) (z : BitVec 64) (hrdx : s.regs.rdx.toBitVec = z) :
    At K s (Post (if z.msb then T else 192) s.regs s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, BitVec.and_self]
          cases h : z.msb
          · simp only [Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 74-75: `x &= x - 1`; more bits in the word? -/
theorem blk_bE (s : MachineData) (x t : BitVec 64) (hrax : s.regs.rax.toBitVec = x)
    (hr14 : s.regs.r14.toBitVec = t) :
    At 74 s (Post (if x &&& t = 0 then 76 else 63) { s.regs with rax := .ofBitVec (x &&& t) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hr14]
      by_cases h : x &&& t = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (x &&& t == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 77-78 (`.Lnextw`): `++w`; the row is done at `w == m`. -/
theorem blk_inc (s : MachineData) (K : BitVec 64) (hrbx : s.regs.rbx.toBitVec = K) :
    At 76 s (Post (if K + 1 = 0 then 84 else 79) { s.regs with rbx := .ofBitVec (K + 1) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbx]
      by_cases h : K + 1 = 0
      · simp only [h, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (K + 1 == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 79-83: `pw += 64`, `x = pg[w]`; skip on while empty. -/
theorem blk_nw (s : MachineData) (B K PW y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hrbx : s.regs.rbx.toBitVec = K) (hr11 : s.regs.r11.toBitVec = PW)
    (hld : Mem.loadInt s.dmem (B + K * 8#64) 8 = some (y.toNat : Int)) :
    At 79 s (Post (if y = 0 then 76 else 63)
      { s.regs with r11 := .ofBitVec (PW + 256#64), rax := .ofBitVec y } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hrbp, hrbx]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr11, BitVec.and_self]
      by_cases h : y = 0
      · simp only [h, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (y == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All]
        sym =>
          kstep 1
          tactic => kfin

/-- Instructions 85-88 (`.Lnextrow`): `++i`, `pgend += m`; the next row if `i < n`. -/
theorem blk_nr (s : MachineData) (B : BitVec 64) (i m n : Nat) (hi : i + 1 < 2 ^ 62) (hn : n < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = B) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) :
    At 84 s (Post (if i + 1 < n then 34 else 89)
      { s.regs with
          r12 := .ofBitVec (BitVec.ofNat 64 (i + 1)), rbp := .ofBitVec (B + BitVec.ofNat 64 (8 * m)) }
      s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 4
    tactic =>
      knorm [hrbp, hr12, hr9, hr8, e, e']
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i + 1 < n
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 190-191 (`.Ltrue`): `TRUE`. -/
theorem blk_true (s : MachineData) : At 189 s (Post 194 { s.regs with rax := .ofBitVec 1#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instruction 193 (`.Lfalse`): `FALSE`. -/
theorem blk_false (s : MachineData) : At 192 s (Post 194 { s.regs with rax := .ofBitVec 0#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin


/-- Instructions 195-201 (`.Lret`): restore the callee-saved registers and return. -/
theorem blk_ret (s : MachineData) (b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64)
    (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4)
    (hz5 : s.zmms.zmm5 = vx b5)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 194 s (fun u => u.pc = ra ∧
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

/-- Instructions 89-90: `r15 = 0` (sparse) goes on to phase 2, else `TRUE`. -/
theorem blk_p2 (s : MachineData) (sk : Nat) (hs : sk < 2 ^ 62) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 sk) :
    At 89 s (Post (if sk = 0 then 91 else 189) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr15, BitVec.and_self, beq0_64 sk (by omega)]
      by_cases h : sk = 0
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

theorem shl3 (a : Nat) : BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (8 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem ushr3 (a : Nat) (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).ushiftRight 3 = BitVec.ofNat 64 (a / 8) := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a) >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

/-- Instructions 92-95: phase 2's `r11 = 8 m`, `64 w = 0`, `pw = perm`. -/
theorem blk_p2i (s : MachineData) (m : Nat) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m) :
    At 91 s (Post 95
      { s.regs with r11 := .ofBitVec (BitVec.ofNat 64 (8 * m)), r12 := .ofBitVec 0, r14 := s.regs.rsi }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 2
        tactic =>
          knorm [hr9, shl3, BitVec.xor_self, BitVec.setWidth_zero]
          kfin

/-- Instructions 99-102 (to `.Llim`): `limit = min(n, 64 w + 64)`. -/
theorem blk_lim (s : MachineData) (W n : Nat) (hW : W < 2 ^ 61) (hn : n < 2 ^ 61)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 W) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) :
    At 98 s (Post 103 { s.regs with r15 := .ofBitVec (BitVec.ofNat 64 (min n (W + 64))) } s.zmms s.dmem s.df) := by
  unfold At
  have e : 64#64 + BitVec.ofNat 64 W = BitVec.ofNat 64 (W + 64) := by rw [BitVec.add_comm, BitVec.ofNat_add]
  sym =>
    kstep 4
    tactic =>
      knorm [hr12, hr8, e]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : W + 64 ≤ n
      · simp only [show decide (((W + 64 : Nat) : Int) ≤ (n : Int)) = true by simp; omega, ↓reduceIte,
          Kraken.Effects.All]
        rw [Nat.min_eq_right h]
        kfin
      · simp only [show decide (((W + 64 : Nat) : Int) ≤ (n : Int)) = false by simp; omega, ↓reduceIte,
          Bool.false_eq_true, Kraken.Effects.All]
        rw [Nat.min_eq_left (by omega)]
        sym =>
          kstep 1
          tactic => kfin

/-- Instructions 104-105 (`.Llim`): `M = 0`, `jj = 64 w`. -/
theorem blk_lim2 (s : MachineData) :
    At 103 s (Post 106 { s.regs with r13 := .ofBitVec 0, rbx := s.regs.r12 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 107-108 (`.Lm`) and 137-138 (`.LiB`): `rbx < limit`? -/
theorem blk_m1 (K T F : Nat) (hK : (K = 106 ∧ T = 109 ∧ F = 119) ∨ (K = 136 ∧ T = 139 ∧ F = 149))
    (s : MachineData) (j l : Nat) (hj : j < 2 ^ 62) (hl : l < 2 ^ 62)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 j) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 l) :
    At K s (Post (if j < l then T else F) s.regs s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 2
    tactic =>
      knorm [hrbx, hr15]
      rw [ge_ofNat j l hj hl]
      by_cases h : j < l
      · simp only [h, show decide (l ≤ j) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All]
        kfin
      · simp only [h, show decide (l ≤ j) = true by simp; omega, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 127-128 (`.LiA`): `i < 64 w`? -/
theorem blk_iA (s : MachineData) (i W : Nat) (hi : i < 2 ^ 62) (hW : W < 2 ^ 62)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 i) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 W) :
    At 126 s (Post (if i < W then 129 else 136) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbx, hr12]
      rw [ge_ofNat i W hi hW]
      by_cases h : i < W
      · simp only [h, show decide (W ≤ i) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All]
        kfin
      · simp only [h, show decide (W ≤ i) = true by simp; omega, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 109-111: `perm[jj] == jj`? -/
theorem blk_m2 (s : MachineData) (PERM : BitVec 64) (j p : Nat) (hp : p < 2 ^ 31) (hj : j < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PERM) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 j)
    (hld : Mem.loadInt s.dmem (PERM + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 p).toNat : Int)) :
    At 109 s (Post (if p = j then 116 else 112) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 p) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrbx]; exact kread hld
    kstep 2
    tactic =>
      knorm [hrbx, ofInt_toNat32, signExtend_ofNat p hp, beq_sub_ofNat p j (by omega) (by omega)]
      by_cases h : p = j
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 112-113 and 139-140: `cl = jj` (or `i`), the constant `c` in `rax`. -/
theorem blk_mov (K T : Nat) (c : BitVec 64)
    (hK : (K = 112 ∧ T = 114 ∧ c = 0x8000000000000000#64) ∨ (K = 139 ∧ T = 141 ∧ c = 0x7FFFFFFFFFFFFFFF#64))
    (s : MachineData) (j : Nat) (hj : j < 2 ^ 31) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 j) :
    At K s (Post T { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 j), rax := .ofBitVec c } s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 2
    tactic =>
      knorm [hrbx, setWidth_ofNat j (by omega), setWidth_ofNat' j (by omega)]
      kfin

/-- Instruction 115: `M |= bit(jj)`. -/
theorem blk_or (s : MachineData) (A B : BitVec 64) (hr13 : s.regs.r13.toBitVec = A)
    (hrax : s.regs.rax.toBitVec = B) :
    At 115 s (Post 116 { s.regs with r13 := .ofBitVec (A ||| B) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hr13, hrax]
      kfin

/-- Instructions 117-118 (`.Lm1`): `++jj`. -/
theorem blk_m4 (s : MachineData) (j : Nat) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 j) :
    At 116 s (Post 106 { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (j + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 2
    tactic =>
      knorm [hrbx, e, e']
      kfin

/-- Instructions 133-135 (`.LnA`) and 146-148 (`.LnB`): `pg += m`, `++i`. -/
theorem blk_nA (K T : Nat) (hK : (K = 132 ∧ T = 126) ∨ (K = 145 ∧ T = 136))
    (s : MachineData) (B D : BitVec 64) (i : Nat) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = B) (hr11 : s.regs.r11.toBitVec = D) :
    At K s (Post T { s.regs with rbp := .ofBitVec (B + D), rbx := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 3
    tactic =>
      knorm [hrbx, hrbp, hr11, e, e']
      kfin

/-- Instructions 120-121 (`.Lmd`): `M == 0`? -/
theorem blk_md (s : MachineData) (M : BitVec 64) (hr13 : s.regs.r13.toBitVec = M) :
    At 119 s (Post (if M = 0 then 149 else 122) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr13, BitVec.and_self]
      by_cases h : M = 0
      · simp only [h, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (M == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 122-125: `rbp = &g[0][w]`, `i = 0`. -/
theorem blk_md2 (s : MachineData) (G : BitVec 64) (W : Nat) (hW : W < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = G) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 W) :
    At 122 s (Post 126
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (W / 8)), rbp := .ofBitVec (G + BitVec.ofNat 64 (W / 8)),
          rbx := .ofBitVec 0 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 2
        tactic =>
          knorm [hrdi, hr12, ushr3 W (by omega), BitVec.xor_self, BitVec.setWidth_zero]
          kfin

/-- Instructions 129-131: `x = g[i][w] & M`; a hit? -/
theorem blk_iA2 (s : MachineData) (B M y : BitVec 64) (hrbp : s.regs.rbp.toBitVec = B)
    (hr13 : s.regs.r13.toBitVec = M) (hld : Mem.loadInt s.dmem B 8 = some (y.toNat : Int)) :
    At 129 s (Post (if y &&& M = 0 then 132 else 153) { s.regs with rax := .ofBitVec (y &&& M) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbp]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr13]
      by_cases h : y &&& M = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (y &&& M == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 142-144: `x = (bits after i) & g[i][w] & M`; a hit? -/
theorem blk_iB2 (s : MachineData) (A B M y : BitVec 64) (hrax : s.regs.rax.toBitVec = A)
    (hrbp : s.regs.rbp.toBitVec = B)
    (hr13 : s.regs.r13.toBitVec = M) (hld : Mem.loadInt s.dmem B 8 = some (y.toNat : Int)) :
    At 142 s (Post (if A &&& y &&& M = 0 then 145 else 171) { s.regs with rax := .ofBitVec (A &&& y &&& M) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbp]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr13, hrax]
      by_cases h : A &&& y &&& M = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (A &&& y &&& M == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false,
          ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 150-152 (`.Lwnext`): `64 w += 64`, `pw += 64`. -/
theorem blk_wn (s : MachineData) (W : Nat) (PW : BitVec 64) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 W)
    (hr14 : s.regs.r14.toBitVec = PW) :
    At 149 s (Post 95
      { s.regs with r12 := .ofBitVec (BitVec.ofNat 64 (W + 64)), r14 := .ofBitVec (PW + 256#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 W + 64#64 = BitVec.ofNat 64 (W + 64) := by rw [BitVec.ofNat_add]
  sym =>
    kstep 3
    tactic =>
      knorm [hr12, hr14, e]
      kfin

/-- Instructions 154-156 (`.LhA`) and 172-174 (`.LhB`): `pgp = g + m * perm[i]`. -/
theorem blk_h (K T : Nat) (hK : (K = 153 ∧ T = 157) ∨ (K = 171 ∧ T = 175))
    (s : MachineData) (G PERM : BitVec 64) (i m p : Nat) (hp : p < 2 ^ 31) (hm : m < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = G) (hrsi : s.regs.rsi.toBitVec = PERM)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m)
    (hld : Mem.loadInt s.dmem (PERM + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 p).toNat : Int)) :
    At K s (Post T
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (m * p)), r10 := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * p))) }
      s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrbx]; exact kread hld
    kstep 2
    tactic =>
      knorm [hrdi, hr9, ofInt_toNat32, signExtend_ofNat p hp,
        toNat_ofNat64 m (by omega), toNat_ofNat64 p (by omega)]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 158-159 (`.LbA`) and 176-177 (`.LbB`): `b = tzcnt x ^ 63`, `x` nonzero. -/
theorem blk_t (K T : Nat) (hK : (K = 157 ∧ T = 160) ∨ (K = 175 ∧ T = 178))
    (s : MachineData) (x : BitVec 64) (hx : x ≠ 0) (hrax : s.regs.rax.toBitVec = x) :
    At K s (Post T { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (63 - x.ctz.toNat)) } s.zmms s.dmem s.df) := by
  unfold At
  have hcl' : x.ctz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.ctz_lt_iff_ne_zero.mpr hx
  obtain ⟨c, hcl, hcdef⟩ : ∃ c, c < 64 ∧ x.ctz = BitVec.ofNat 64 c := ⟨x.ctz.toNat, hcl', by simp⟩
  have hct : x.ctz.toNat = c := by rw [hcdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hct]
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hcdef, xor63 ⟨c, hcl⟩]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 160-163 and 178-181: `posp = perm[64 w + b]` (base `r14`), `pgp[SETWD(posp)]`. -/
theorem blk_ld (K T : Nat) (hK : (K = 160 ∧ T = 164) ∨ (K = 178 ∧ T = 182))
    (s : MachineData) (PW GP y : BitVec 64) (c p : Nat) (hc : c < 64) (hp : p < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr14 : s.regs.r14.toBitVec = PW) (hr10 : s.regs.r10.toBitVec = GP)
    (hlp : Mem.loadInt s.dmem (PW + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 p).toNat : Int))
    (hly : Mem.loadInt s.dmem (GP + BitVec.ofNat 64 (8 * (p / 64))) 8 = some (y.toNat : Int)) :
    At K s (Post T
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 p), rdx := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hrcx]; exact kread hlp
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hr10, ofInt_toNat32, signExtend_ofNat p hp, setWidth_ofNat p (by omega), ushr6 p (by omega)]
          exact kread hly
        kstep 0
        tactic =>
          knorm [hrcx, ofInt_toNat32, signExtend_ofNat p hp, setWidth_ofNat p (by omega),
            setWidth_ofNat' p (by omega), ushr6 p (by omega)]
          kfin

theorem lea_m1 (y : BitVec 64) : y + BitVec.ofInt 64 ((-1 : _root_.Int64).toInt) = y - 1 := by
  rw [BitVec.sub_eq_add_neg]; exact congrArg (y + ·) (by decide)

/-- Instructions 167 and 185: `rdx = x - 1`. -/
theorem blk_dec1 (K T : Nat) (hK : (K = 167 ∧ T = 168) ∨ (K = 185 ∧ T = 186))
    (s : MachineData) (x : BitVec 64) (hrax : s.regs.rax.toBitVec = x) :
    At K s (Post T { s.regs with rdx := .ofBitVec (x - 1) } s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    tactic =>
      knorm [hrax, lea_m1]
      kfin

/-- Instructions 168-170 and 186-188: `x &= x - 1`; more bits, or the next row. -/
theorem blk_clr (K T F : Nat) (hK : (K = 168 ∧ T = 132 ∧ F = 157) ∨ (K = 186 ∧ T = 145 ∧ F = 175))
    (s : MachineData) (x t : BitVec 64) (hrax : s.regs.rax.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = t) :
    At K s (Post (if x &&& t = 0 then T else F) { s.regs with rax := .ofBitVec (x &&& t) } s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hrdx]
      by_cases h : x &&& t = 0
      · simp only [h, beq_self_eq_true, show ((0 : BitVec 64) == 0#64) = true from rfl, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        sym =>
          kstep 1
          tactic => kfin
      · simp only [h, show (x &&& t == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false,
          ↓reduceIte, Kraken.Effects.All]
        kfin
end NautyVerified.Hybrid.IaAsm
