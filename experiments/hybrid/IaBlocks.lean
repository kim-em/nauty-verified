import IaStep

/-!
# Blocks of `isautom_core`

Each lemma runs one straight-line block (up to its branch) and states the exact machine data it
ends in. Instruction numbers are positions in `iaProgram` (labels count). The shifts by `%cl`
(`blk_nd2`, `blk_bA`, `blk_bC`) split on the count (`0`, `1`, other) for their flags; the
registers are the same in each case.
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

set_option maxRecDepth 20000 in
/-- Instructions 1-13: park `rbx, rbp, r12, r13, r14` in `xmm0-4`; `r14 = 1 << 63`; `m`, `n`
    sign-extended, `digraph` in `r13d`, `i = 0`, `pgend = g + m`; `0 < n`. -/
theorem blk_entry (s : MachineData) (m n : Nat) (hm : m < 2 ^ 31) (hn : n < 2 ^ 31) (hn0 : 0 < n)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    At 0 s (Post 14
      { s.regs with
          r14 := .ofBitVec 0x8000000000000000#64, r9 := .ofBitVec (BitVec.ofNat 64 m), r8 := .ofBitVec (BitVec.ofNat 64 n),
          r13 := .ofBitVec (s.regs.rdx.toBitVec.setWidth 32 |>.setWidth 64), r12 := .ofBitVec 0,
          rbp := .ofBitVec (s.regs.rdi.toBitVec + BitVec.ofNat 64 (8 * m)) }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec, zmm4 := vx s.regs.r14.toBitVec }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 13
    tactic =>
      knorm [hr8, hcx, BitVec.xor_self, BitVec.setWidth_zero, signExtend_ofNat n hn, signExtend_ofNat m hm]
      rw [ge64, toInt_ofNat64 n (by omega)]
      simp only [show decide ((n : Int) ≤ (0#64).toInt) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All]
      kfin

/-- Instructions 15-19 (`.L14`): `pgp = g + m * perm[i]`; `digraph`? -/
theorem blk_row (s : MachineData) (G PERM : BitVec 64) (dg : BitVec 32) (i m p : Nat) (hp : p < 2 ^ 31)
    (hm : m < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = G) (hrsi : s.regs.rsi.toBitVec = PERM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m)
    (hr13 : s.regs.r13.toBitVec = dg.setWidth 64)
    (hld : Mem.loadInt s.dmem (PERM + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 p).toNat : Int)) :
    At 14 s (Post (if dg = 0 then 20 else 31)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (m * p)), r10 := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * p))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr12]; exact kread hld
    kstep 4
    tactic =>
      knorm [hrdi, hr9, hr13, ofInt_toNat32, signExtend_ofNat p hp, sw32_64', BitVec.and_self,
        toNat_ofNat64 m (by omega), toNat_ofNat64 p (by omega)]
      by_cases h : dg = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (dg == 0#32) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 20-27: `w = SETWD(i)`, `pw = perm + 64 w`, `k = w - m`, `cl = i`, the mask. -/
theorem blk_nd1 (s : MachineData) (PERM : BitVec 64) (i m : Nat) (hi : i < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PERM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m) :
    At 20 s (Post 28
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

/-- Instruction 28: `BITMASK(SETBT(i))` by `shr %cl`. -/
theorem blk_nd2 (s : MachineData) (i : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i)
    (hrax : s.regs.rax.toBitVec = 9223372036854775807#64) :
    At 28 s (Post 29 { s.regs with rax := .ofBitVec (9223372036854775807#64 >>> (i % 64)) } s.zmms s.dmem s.df) := by
  unfold At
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

/-- Instructions 29-30: `x = pg[w] & mask`, then to `.L9`. -/
theorem blk_nd3 (s : MachineData) (B K : BitVec 64) (y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hrbx : s.regs.rbx.toBitVec = K)
    (hld : Mem.loadInt s.dmem (B + K * 8#64) 8 = some (y.toNat : Int)) :
    At 29 s (Post 36 { s.regs with rax := .ofBitVec (s.regs.rax.toBitVec &&& y) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbp, hrbx]; exact kread hld
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 32-35 (`.L8`, digraph): `k = -m`, `pw = perm`, `x = pg[0]`. -/
theorem blk_dig (s : MachineData) (B PERM : BitVec 64) (m : Nat) (y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m)
    (hrsi : s.regs.rsi.toBitVec = PERM)
    (hld : Mem.loadInt s.dmem (B + (-BitVec.ofNat 64 m) * 8#64) 8 = some (y.toNat : Int)) :
    At 31 s (Post 36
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

/-- Instructions 37-38 (`.L9`): `x == 0`? -/
theorem blk_test (s : MachineData) (x : BitVec 64) (hrax : s.regs.rax.toBitVec = x) :
    At 36 s (Post (if x = 0 then 53 else 39) s.regs s.zmms s.dmem s.df) := by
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

set_option maxRecDepth 20000 in
/-- Instructions 40-42 (`.L12`): `b = lzcnt(x)`, `(1 << 63) >> b` (from `r14`) by `shr %cl`. `x` is
    nonzero (the `testq`/`je` before `.L12`), so `b < 64`; the flags `lzcnt` leaves undefined are
    rewritten by the `xorq` (43) before the next flag read (`testq`/`jns`, 49-50). -/
theorem blk_bA (s : MachineData) (x : BitVec 64) (hx : x ≠ 0) (hrax : s.regs.rax.toBitVec = x)
    (hr14 : s.regs.r14.toBitVec = 0x8000000000000000#64) :
    At 39 s (Post 43
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 x.clz.toNat),
          rdx := .ofBitVec (0x8000000000000000#64 >>> x.clz.toNat) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hcl' : x.clz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.clz_lt_iff_ne_zero.mpr hx
  obtain ⟨c, hcl, hcdef⟩ : ∃ c, c < 64 ∧ x.clz = BitVec.ofNat 64 c := ⟨x.clz.toNat, hcl', by simp⟩
  have hct : x.clz.toNat = c := by rw [hcdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hct]
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, hr14, hcdef, cnt6']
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
/-- Instructions 43-47: clear the bit, `posp = perm[64 w + b]`, `pgp[SETWD(posp)]`. -/
theorem blk_bB (s : MachineData) (x D PW GP y : BitVec 64) (c p : Nat) (hc : c < 64) (hp : p < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = D)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr11 : s.regs.r11.toBitVec = PW) (hr10 : s.regs.r10.toBitVec = GP)
    (hlp : Mem.loadInt s.dmem (PW + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 p).toNat : Int))
    (hly : Mem.loadInt s.dmem (GP + BitVec.ofNat 64 (8 * (p / 64))) 8 = some (y.toNat : Int)) :
    At 43 s (Post 48
      { s.regs with
          rax := .ofBitVec (x ^^^ D), rcx := .ofBitVec (BitVec.ofNat 64 p), rdx := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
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
          knorm [hrax, hrdx, hrcx, ofInt_toNat32, signExtend_ofNat p hp, setWidth_ofNat p (by omega),
            setWidth_ofNat' p (by omega), ushr6 p (by omega)]
          kfin

/-- Instruction 48: `pgp[SETWD(posp)] << SETBT(posp)` by `shl %cl`. -/
theorem blk_bC (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrdx : s.regs.rdx.toBitVec = y) :
    At 48 s (Post 49 { s.regs with rdx := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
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
/-- Instructions 49-50: `!ISELEMENT` (the sign bit clear) exits with `FALSE`. -/
theorem blk_bD (s : MachineData) (z : BitVec 64) (hrdx : s.regs.rdx.toBitVec = z) :
    At 49 s (Post (if z.msb then 51 else 69) s.regs s.zmms s.dmem s.df) := by
  unfold At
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

/-- Instructions 51-52: more bits in the word? -/
theorem blk_bE (s : MachineData) (x : BitVec 64) (hrax : s.regs.rax.toBitVec = x) :
    At 51 s (Post (if x = 0 then 53 else 39) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, BitVec.and_self]
      by_cases h : x = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (x == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 54-55 (`.L10`): `++w`; the row is done at `w == m`. -/
theorem blk_inc (s : MachineData) (K : BitVec 64) (hrbx : s.regs.rbx.toBitVec = K) :
    At 53 s (Post (if K + 1 = 0 then 61 else 56) { s.regs with rbx := .ofBitVec (K + 1) } s.zmms s.dmem s.df) := by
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

/-- Instructions 56-60: `pw += 64`, `x = pg[w]`; skip on while empty. -/
theorem blk_nw (s : MachineData) (B K PW y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hrbx : s.regs.rbx.toBitVec = K) (hr11 : s.regs.r11.toBitVec = PW)
    (hld : Mem.loadInt s.dmem (B + K * 8#64) 8 = some (y.toNat : Int)) :
    At 56 s (Post (if y = 0 then 53 else 39)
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

/-- Instructions 62-65 (`.L13`): `++i`, `pgend += m`; the next row if `i < n`. -/
theorem blk_nr (s : MachineData) (B : BitVec 64) (i m n : Nat) (hi : i + 1 < 2 ^ 62) (hn : n < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = B) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) :
    At 61 s (Post (if i + 1 < n then 14 else 66)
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

/-- Instructions 67-68 (`.L7`): `TRUE`. -/
theorem blk_true (s : MachineData) : At 66 s (Post 71 { s.regs with rax := .ofBitVec 1#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instruction 70 (`.L11`): `FALSE`. -/
theorem blk_false (s : MachineData) : At 69 s (Post 71 { s.regs with rax := .ofBitVec 0#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 72-77 (`.L15`): restore the callee-saved registers and return. -/
theorem blk_ret (s : MachineData) (b0 b1 b2 b3 b4 : BitVec 64) (ra : _root_.Int64)
    (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 71 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rbx := .ofBitVec b0, rbp := .ofBitVec b1, r12 := .ofBitVec b2,
            r13 := .ofBitVec b3, r14 := .ofBitVec b4, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 6
    tactic =>
      knorm [hz0, hz1, hz2, hz3, hz4, vx_low]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.IaAsm
