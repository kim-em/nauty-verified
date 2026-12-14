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
/-- Instructions 1-11: park `rbx, rbp, r12, r13` in `xmm0-3`; `m`, `n` sign-extended, `digraph` in
    `r13d`, `i = 0`, `pgend = g + m`; `0 < n`. -/
theorem blk_entry (s : MachineData) (m n : Nat) (hm : m < 2 ^ 31) (hn : n < 2 ^ 31) (hn0 : 0 < n)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    At 0 s (Post 12
      { s.regs with
          r9 := .ofBitVec (BitVec.ofNat 64 m), r8 := .ofBitVec (BitVec.ofNat 64 n),
          r13 := .ofBitVec (s.regs.rdx.toBitVec.setWidth 32 |>.setWidth 64), r12 := .ofBitVec 0,
          rbp := .ofBitVec (s.regs.rdi.toBitVec + BitVec.ofNat 64 (8 * m)) }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 11
    tactic =>
      knorm [hr8, hcx, BitVec.xor_self, BitVec.setWidth_zero, signExtend_ofNat n hn, signExtend_ofNat m hm]
      rw [ge64, toInt_ofNat64 n (by omega)]
      simp only [show decide ((n : Int) ≤ (0#64).toInt) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All]
      kfin

/-- Instructions 13-17 (`.L14`): `pgp = g + m * perm[i]`; `digraph`? -/
theorem blk_row (s : MachineData) (G PERM : BitVec 64) (dg : BitVec 32) (i m p : Nat) (hp : p < 2 ^ 31)
    (hm : m < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = G) (hrsi : s.regs.rsi.toBitVec = PERM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m)
    (hr13 : s.regs.r13.toBitVec = dg.setWidth 64)
    (hld : Mem.loadInt s.dmem (PERM + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 p).toNat : Int)) :
    At 12 s (Post (if dg = 0 then 18 else 29)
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

/-- Instructions 18-25: `w = SETWD(i)`, `pw = perm + 64 w`, `k = w - m`, `cl = i`, the mask. -/
theorem blk_nd1 (s : MachineData) (PERM : BitVec 64) (i m : Nat) (hi : i < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PERM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m) :
    At 18 s (Post 26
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

/-- Instructions 38-40 (`.L12`): `r = bsr(x)`, `1 << r`. -/
theorem blk_bA (s : MachineData) (x : BitVec 64) (hx : x ≠ 0) (hrax : s.regs.rax.toBitVec = x) :
    At 37 s (Post 41
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (63 - x.clz.toNat)), rdx := .ofBitVec (1#64 <<< (63 - x.clz.toNat)) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hcl : x.clz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.clz_lt_iff_ne_zero.mpr hx
  have bsr_eq : 63#64 - x.clz = BitVec.ofNat 64 (63 - x.clz.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega
  sym =>
    kstep 3
    tactic =>
      have hx' : (x == 0) = false := by simpa using hx
      knorm [hrax, hx', bsr_eq, cnt6', Bool.false_eq_true, ↓reduceIte]
      have hlt : 63 - x.clz.toNat < 64 := by omega
      generalize 63 - x.clz.toNat = c at *
      rw [Nat.mod_eq_of_lt hlt]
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

/-- Instruction 26: `BITMASK(SETBT(i))` by `shr %cl`. -/
theorem blk_nd2 (s : MachineData) (i : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i)
    (hrax : s.regs.rax.toBitVec = 9223372036854775807#64) :
    At 26 s (Post 27 { s.regs with rax := .ofBitVec (9223372036854775807#64 >>> (i % 64)) } s.zmms s.dmem s.df) := by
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

/-- Instructions 27-28: `x = pg[w] & mask`, then to `.L9`. -/
theorem blk_nd3 (s : MachineData) (B K : BitVec 64) (y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hrbx : s.regs.rbx.toBitVec = K)
    (hld : Mem.loadInt s.dmem (B + K * 8#64) 8 = some (y.toNat : Int)) :
    At 27 s (Post 34 { s.regs with rax := .ofBitVec (s.regs.rax.toBitVec &&& y) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbp, hrbx]; exact kread hld
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 30-33 (`.L8`, digraph): `k = -m`, `pw = perm`, `x = pg[0]`. -/
theorem blk_dig (s : MachineData) (B PERM : BitVec 64) (m : Nat) (y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m)
    (hrsi : s.regs.rsi.toBitVec = PERM)
    (hld : Mem.loadInt s.dmem (B + (-BitVec.ofNat 64 m) * 8#64) 8 = some (y.toNat : Int)) :
    At 29 s (Post 34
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

/-- Instructions 35-36 (`.L9`): `x == 0`? -/
theorem blk_test (s : MachineData) (x : BitVec 64) (hrax : s.regs.rax.toBitVec = x) :
    At 34 s (Post (if x = 0 then 52 else 37) s.regs s.zmms s.dmem s.df) := by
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

theorem xor63 : ∀ k : Fin 64, ((BitVec.ofNat 64 (63 - k.val)).setWidth 32 ^^^ 63#32).setWidth 64 =
    BitVec.ofNat 64 k.val := by decide

/-- Instructions 41-46: clear the bit, `b`, `posp = perm[64 w + b]`, `pgp[SETWD(posp)]`. -/
theorem blk_bB (s : MachineData) (x D PW GP y : BitVec 64) (c p : Nat) (hc : c < 64) (hp : p < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = D)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (63 - c))
    (hr11 : s.regs.r11.toBitVec = PW) (hr10 : s.regs.r10.toBitVec = GP)
    (hlp : Mem.loadInt s.dmem (PW + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 p).toNat : Int))
    (hly : Mem.loadInt s.dmem (GP + BitVec.ofNat 64 (8 * (p / 64))) 8 = some (y.toNat : Int)) :
    At 41 s (Post 47
      { s.regs with
          rax := .ofBitVec (x ^^^ D), rcx := .ofBitVec (BitVec.ofNat 64 p), rdx := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  have e63 := xor63 ⟨c, hc⟩
  simp only at e63
  sym =>
    kstep 2
    kstep 1
    case hread => tactic => knorm [hr11, hrcx, e63]; exact kread hlp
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
          knorm [hrax, hrdx, hrcx, e63, ofInt_toNat32, signExtend_ofNat p hp, setWidth_ofNat p (by omega),
            setWidth_ofNat' p (by omega), ushr6 p (by omega)]
          kfin

/-- Instruction 47: `pgp[SETWD(posp)] << SETBT(posp)` by `shl %cl`. -/
theorem blk_bC (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrdx : s.regs.rdx.toBitVec = y) :
    At 47 s (Post 48 { s.regs with rdx := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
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
/-- Instructions 48-49: `!ISELEMENT` (the sign bit clear) exits with `FALSE`. -/
theorem blk_bD (s : MachineData) (z : BitVec 64) (hrdx : s.regs.rdx.toBitVec = z) :
    At 48 s (Post (if z.msb then 50 else 68) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 50-51: more bits in the word? -/
theorem blk_bE (s : MachineData) (x : BitVec 64) (hrax : s.regs.rax.toBitVec = x) :
    At 50 s (Post (if x = 0 then 52 else 37) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 53-54 (`.L10`): `++w`; the row is done at `w == m`. -/
theorem blk_inc (s : MachineData) (K : BitVec 64) (hrbx : s.regs.rbx.toBitVec = K) :
    At 52 s (Post (if K + 1 = 0 then 60 else 55) { s.regs with rbx := .ofBitVec (K + 1) } s.zmms s.dmem s.df) := by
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

/-- Instructions 55-59: `pw += 64`, `x = pg[w]`; skip on while empty. -/
theorem blk_nw (s : MachineData) (B K PW y : BitVec 64)
    (hrbp : s.regs.rbp.toBitVec = B) (hrbx : s.regs.rbx.toBitVec = K) (hr11 : s.regs.r11.toBitVec = PW)
    (hld : Mem.loadInt s.dmem (B + K * 8#64) 8 = some (y.toNat : Int)) :
    At 55 s (Post (if y = 0 then 52 else 37)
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

/-- Instructions 61-64 (`.L13`): `++i`, `pgend += m`; the next row if `i < n`. -/
theorem blk_nr (s : MachineData) (B : BitVec 64) (i m n : Nat) (hi : i + 1 < 2 ^ 62) (hn : n < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = B) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 m) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) :
    At 60 s (Post (if i + 1 < n then 12 else 65)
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

/-- Instructions 66-67 (`.L7`): `TRUE`. -/
theorem blk_true (s : MachineData) : At 65 s (Post 70 { s.regs with rax := .ofBitVec 1#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instruction 69 (`.L11`): `FALSE`. -/
theorem blk_false (s : MachineData) : At 68 s (Post 70 { s.regs with rax := .ofBitVec 0#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 71-75 (`.L15`): restore the callee-saved registers and return. -/
theorem blk_ret (s : MachineData) (b0 b1 b2 b3 : BitVec 64) (ra : _root_.Int64)
    (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 70 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rbx := .ofBitVec b0, rbp := .ofBitVec b1, r12 := .ofBitVec b2,
            r13 := .ofBitVec b3, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hz0, hz1, hz2, hz3, vx_low]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.IaAsm
