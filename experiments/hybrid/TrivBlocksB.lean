import TrivBlocksA

/-!
# Blocks of `refine_trivial`: the cell walk, the cell end and a pair cell

Instructions 22-52 and 209-216: the loop test, the cell end `cell2 = posp[cell1]`, a
singleton cell (`.Lsingle`, unlinked unless it is cell 0), the size test, and the pair
fast path (both memberships by `shlx` to the sign, swap if `a0` is out, split iff exactly
one is in).
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineCells

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout triv]

omit [Kraken.WellFormedLayout triv] in
theorem beq0_32 (b : Nat) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 b == 0#32) = decide (b = 0) := by
  by_cases h : b = 0
  · subst h; rfl
  · have : BitVec.ofNat 32 b ≠ 0#32 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp at this; omega
    simp [h, this]

omit [Kraken.WellFormedLayout triv] in
theorem sw_sext (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_signExtend, hk]
  intro _; omega

omit [Kraken.WellFormedLayout triv] in
theorem sw32_64' (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

/-- Instructions 23-24: leave if `cell1 ≥ n`. -/
theorem blk_test (s : MachineData) (A : BitVec 64) (n c : Nat) (hn : n < 2 ^ 31) (hc : c < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (h64 : Mem.loadInt s.dmem (A + 64#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 22 s (Post (if n ≤ c then 217 else 25) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h64
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr8, ofInt_toNat32, setWidth_ofNat c (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hc, toInt_ofNat32 _ hn]
          by_cases h : n ≤ c
          · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

omit [Kraken.WellFormedLayout triv] in
theorem beq_sub64' (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

/-- Instructions 25-27: `cell2 = posp[cell1]`; is the cell a singleton (`cell2 = cell1`)? -/
theorem blk_posp (s : MachineData) (PP : BitVec 64) (c e : Nat) (hc : c < 2 ^ 31) (he : e < 2 ^ 31)
    (hr11 : s.regs.r11.toBitVec = PP) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hld : Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 e).toNat : Int)) :
    At 25 s (Post (if e = c then 209 else 28) { s.regs with r14 := .ofBitVec (BitVec.ofNat 64 e) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hr8]; exact kread hld
    kstep 0
    kstep 2
    tactic =>
      knorm [hr8, signExtend_ofNat e he, beq_sub64' e c (by omega) (by omega)]
      by_cases h : e = c
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 210-212 (`.Lsingle`): a singleton cell: `next = count[cell1]`; is `cell1 = 0`? -/
theorem blk_single (s : MachineData) (C : BitVec 64) (c : Nat) (x : BitVec 32) (hc : c < 2 ^ 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hlc : Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * c)) 4 = some (x.toNat : Int)) :
    At 209 s (Post (if c = 0 then 214 else 213)
      { s.regs with rax := .ofBitVec (x.signExtend 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hr8]; exact kread hlc
    kstep 2
    tactic =>
      knorm [hr8, BitVec.and_self, setWidth_ofNat c hc, beq0_32 c hc, ofInt_toNat32]
      by_cases h : c = 0
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 213: `count[prev] = next`. -/
theorem blk_unlink (s : MachineData) (C : BitVec 64) (pv : Nat) (x : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = C) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 pv)
    (hrax : s.regs.rax.toBitVec = x.signExtend 64)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4).isSome) :
    At 213 s (Post 214 s.regs s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * pv)) 4 x.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hrsi]; exact hm
    kstep 0
    tactic =>
      knorm [hrbx, hrsi, hrax, sw_sext]
      kfin

/-- Instructions 215-216: `cell1 = next`. -/
theorem blk_head (s : MachineData) :
    At 214 s (Post 22 { s.regs with r8 := s.regs.rax } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

omit [Kraken.WellFormedLayout triv] in
theorem sub_ofNat64 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Instructions 28-31: `cell2 - cell1 = 1` (a pair) or the general partition (`.Lgen`). -/
theorem blk_size (s : MachineData) (c e : Nat) (hce : c < e) (he : e < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 e) :
    At 28 s (Post (if e - c = 1 then 32 else 53) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (e - c)) }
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
          knorm [hr8, hr14, sub_ofNat64 e c (by omega) (by omega), show BitVec.ofInt 64 (1 : Int64).toInt = 1#64 by decide,
            beq_sub64' (e - c) 1 (by omega) (by omega)]
          by_cases h : e - c = 1
          · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-! ## Membership by `shlx` to the sign -/

omit [Kraken.WellFormedLayout triv] in
theorem shr6 (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 ((BitVec.ofNat 32 c).ushiftRight 6) = BitVec.ofNat 64 (c / 64) := by
  apply BitVec.eq_of_toNat_eq
  have : ((BitVec.ofNat 32 c).ushiftRight 6).toNat = c / 64 := by
    show ((BitVec.ofNat 32 c) >>> 6).toNat = c / 64
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, this]

omit [Kraken.WellFormedLayout triv] in
theorem and63 (y : Nat) (hy : y < 2 ^ 64) : (BitVec.ofNat 64 y).toNat &&& 63 = y % 64 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

omit [Kraken.WellFormedLayout triv] in
theorem getLsbD_bit (v i : Nat) : (bit v).getLsbD i = decide (i + v % 64 = 63) := by
  have hk : v % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [bit, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases h : i + v % 64 = 63
  · simp [h]; omega
  · simp [h]; omega

omit [Kraken.WellFormedLayout triv] in
/-- `shlx` by `v` (mod 64) moves bit `v` of a set word (`bit v`) to the sign. -/
theorem msb_shl (w : BitVec 64) (v : Nat) : (w <<< (v % 64)).msb = (w &&& bit v != 0#64) := by
  have hk : v % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [BitVec.msb_eq_getLsbD_last]
  simp only [BitVec.getLsbD_shiftLeft]
  simp only [show 64 - 1 = 63 from rfl, show (63 < 64) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    decide_true, Bool.true_and]
  by_cases hb : w.getLsbD (63 - v % 64)
  · have : (w &&& bit v) ≠ 0#64 := by
      intro e
      have := congrArg (fun x => x.getLsbD (63 - v % 64)) e
      simp only [BitVec.getLsbD_and, getLsbD_bit, hb, BitVec.getLsbD_zero] at this
      simp at this; omega
    have h63 : decide (63 < v % 64) = false := decide_eq_false (by omega)
    rw [h63, bne_iff_ne.mpr this, hb]; rfl
  · have : (w &&& bit v) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, getLsbD_bit, BitVec.getLsbD_zero]
      by_cases h : i + v % 64 = 63
      · have : i = 63 - v % 64 := by omega
        subst this; simp [hb]
      · simp [h]
    simp [this, hb]

omit [Kraken.WellFormedLayout triv] in
theorem isElt_msb' (a : Nat → BitVec 64) (v : Nat) : isElt a v = (a (v / 64) <<< (v % 64)).msb := by
  rw [msb_shl]; rfl

/-- Hide the status flags behind a variable, so that `kstep` does not evaluate them. -/
theorem hide_flags {P : MachineState → Prop} {r : Reg64s} {z : RegZmms}
    {st : StatusFlags} {df : Bool} {m : DataMem} {pc : _root_.Int64}
    (h : ∀ S : StatusFlags, S = st → Eventually (step1 triv.toExecutable) P
      ⟨{regs := r, zmms := z, status := S, df := df, dmem := m}, pc⟩) :
    Eventually (step1 triv.toExecutable) P ⟨{regs := r, zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  h st rfl

/-! ## A pair cell (`cell2 = cell1 + 1`) -/

/-- Instructions 32-33: `a0 = lab[cell1]`, `a1 = lab[cell2]`. -/
theorem blk_pload (s : MachineData) (LAB : BitVec 64) (c e : Nat) (x y : BitVec 32)
    (hr10 : s.regs.r10.toBitVec = LAB) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 e)
    (hx : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c)) 4 = some (x.toNat : Int))
    (hy : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * e)) 4 = some (y.toNat : Int)) :
    At 32 s (Post 34 { s.regs with rcx := .ofBitVec (x.setWidth 64), rdx := .ofBitVec (y.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hx
    kstep 1
    case hread => tactic => knorm [hr10, hr14]; exact kread hy
    kstep 0
    tactic =>
      knorm [ofInt_toNat32]
      kfin

/-- Instruction 42: `rax ^= r15`: the sign says exactly one of `a0, a1` is in `gptr`. -/
theorem blk_pxor (s : MachineData) (a b : BitVec 64) (hr15 : s.regs.r15.toBitVec = a)
    (hrax : s.regs.rax.toBitVec = b) :
    At 42 s (Post 43 { s.regs with rax := .ofBitVec (b ^^^ a) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hr15, hrax]
      kfin

/-- Instructions 45-46: `a0` is out: `lab[cell1] = a1`, `lab[cell2] = a0`. -/
theorem blk_pswap (s : MachineData) (LAB : BitVec 64) (c e : Nat) (x y : BitVec 32)
    (hr10 : s.regs.r10.toBitVec = LAB) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 e)
    (hrcx : s.regs.rcx.toBitVec = x.setWidth 64) (hrdx : s.regs.rdx.toBitVec = y.setWidth 64)
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c)) 4 y.toInt)
      (LAB + BitVec.ofNat 64 (4 * e)) 4).isSome) :
    At 45 s (Post 47 s.regs s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * c)) 4 y.toInt)
        (LAB + BitVec.ofNat 64 (4 * e)) 4 x.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hr8]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr10, hr8, hr14, hrdx, sw32_64']; exact hm2
    kstep 0
    tactic =>
      knorm [hr10, hr8, hr14, hrcx, hrdx, sw32_64']
      kfin

/-- Instructions 50-52: a split at `c1 = cell2`, `c2 = cell1` (`.Lsplit`). -/
theorem blk_pset (s : MachineData) :
    At 50 s (Post 153 { s.regs with rbp := s.regs.r14, r9 := s.regs.r8 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm []
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 34-37: the sign of `r15` is `a0 ∈ gptr`. -/
theorem blk_pbit0 (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.rcx.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 34 s (Post 38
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
/-- Instructions 38-41: the sign of `rax` is `a1 ∈ gptr`. -/
theorem blk_pbit1 (s : MachineData) (G w : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hsrc : s.regs.rdx.toBitVec = BitVec.ofNat 64 v) (hr12 : s.regs.r12.toBitVec = G)
    (hw : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (v / 64))) 8 = some (w.toNat : Int)) :
    At 38 s (Post 42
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
          have hn : s.regs.rdx.toNat = v := by
            rw [← UInt64.toNat_toBitVec, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, hsrc, setWidth_ofNat v (by omega), sw32_64', shr6 v (by omega), hr12, and63 v (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 43-44: keep the pair in place if `a0 ∈ gptr`. -/
theorem blk_psgn0 (s : MachineData) (z : BitVec 64) (hreg : s.regs.r15.toBitVec = z) :
    At 43 s (Post (if z.msb then 47 else 45) s.regs s.zmms s.dmem s.df) := by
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
/-- Instructions 48-49: no split unless exactly one of `a0, a1` is in `gptr`. -/
theorem blk_psgn1 (s : MachineData) (z : BitVec 64) (hreg : s.regs.rax.toBitVec = z) :
    At 47 s (Post (if z.msb then 50 else 205) s.regs s.zmms s.dmem s.df) := by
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

end NautyVerified.Hybrid.TrivAsm
