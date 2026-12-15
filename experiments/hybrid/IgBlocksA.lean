import IgState

/-!
# Blocks of `isautom_sg_core`: entry, row test, degree test, counter

Instruction numbers are positions in `igProgram` (labels count): `0` the entry, `20` `L15`
(the row), `26` `L8` (the degree test), `30` the counter test, `33` `L18`.
-/

namespace NautyVerified.Hybrid.IgAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem sw32_64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem msb_small (n : Nat) (hn : n < 2 ^ 31) : (BitVec.ofNat 32 n).msb = false := by
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega

theorem beq_ofNat_zero (n : Nat) (hn : n < 2 ^ 31) (hn0 : 0 < n) : (BitVec.ofNat 32 n == 0#32) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro e; have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega

theorem sub_beq_zero (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      omega
    simp [this, h]

/-- `jle` after `testl c, c`. -/
theorem le0 (c : BitVec 32) : (c.msb != false || c == 0#32) = decide (c.toInt ≤ 0) := by
  have := le32 c 0#32
  simp only [BitVec.sub_zero, show (0#32).toInt = 0 from rfl, Int.sub_zero] at this
  rw [← this]
  by_cases h : c.msb <;> simp [h]

variable [Kraken.WellFormedLayout ig]

set_option maxRecDepth 20000 in
/-- Instructions 1-19: park the callee-saved registers and `a` in `xmm0-6`, load the fields;
    `0 < n`; `i = 0`. -/
theorem blk_entry (s : MachineData) (A V D Ee Pp M : BitVec 64) (dg val : BitVec 32) (n : Nat)
    (hn : n < 2 ^ 31) (hn0 : 0 < n) (hA : s.regs.rdi.toBitVec = A)
    (h0 : Mem.loadInt s.dmem A 8 = some (V.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (D.toNat : Int))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (Ee.toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (Pp.toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (M.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 4 = some (dg.toNat : Int))
    (h52 : Mem.loadInt s.dmem (A + 52#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 4 = some (val.toNat : Int)) :
    At 0 s (Post 20
      { s.regs with
          rax := .ofBitVec 1, r8 := .ofBitVec V, r9 := .ofBitVec D, r10 := .ofBitVec Ee,
          r11 := .ofBitVec Pp, rbx := .ofBitVec M, r12 := .ofBitVec (dg.setWidth 64),
          rbp := .ofBitVec (BitVec.ofNat 64 n), r13 := .ofBitVec (val.setWidth 64), r15 := .ofBitVec 0 }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec,
          zmm4 := vx s.regs.r14.toBitVec, zmm5 := vx s.regs.r15.toBitVec,
          zmm6 := vx A }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 8
    case hread => tactic => knorm [hA]; exact kread h0
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h24
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h32
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h48
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h52
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hA, ofInt_toNat, ofInt_toNat32, sw32_64, BitVec.and_self]
          rw [msb_small n hn, beq_ofNat_zero n hn hn0]
          simp only [Bool.bne_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          sym =>
            kstep 1
            tactic =>
              knorm [BitVec.xor_self, BitVec.setWidth_zero, setWidth_ofNat' n (by omega)]
              kfin

/-- Instructions 21-25 (`L15`): `pi = p[i]`; `pi != i || digraph`? -/
theorem blk_row (s : MachineData) (Pp : BitVec 64) (dg : BitVec 32) (i pi : Nat) (hpi : pi < 2 ^ 31)
    (hi : i < 2 ^ 31)
    (hr11 : s.regs.r11.toBitVec = Pp) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = dg.setWidth 64)
    (hld : Mem.loadInt s.dmem (Pp + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 pi).toNat : Int)) :
    At 20 s (Post (if pi = i ∧ dg = 0 then 78 else 26)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 pi) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hr15]; exact kread hld
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr11, hr15, ofInt_toNat32, signExtend_ofNat pi hpi]
          rw [sub_beq_zero pi i (by omega) (by omega)]
          by_cases h : pi = i
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, true_and]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [hr12, sw32_64, BitVec.and_self]
                    by_cases hd : dg = 0
                    · simp only [hd, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
                      kfin
                    · simp only [hd, show (dg == 0#32) = false from beq_eq_false_iff_ne.mpr hd, ↓reduceIte,
                        Kraken.Effects.All, Bool.false_eq_true]
                      kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, false_and]
            kfin

/-- Instructions 27-29 (`L8`): `di = d[i]`; `d[pi] != di`? -/
theorem blk_deg (s : MachineData) (D : BitVec 64) (i pi : Nat) (di dpi : BitVec 32)
    (hr9 : s.regs.r9.toBitVec = D) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 i)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pi)
    (hli : Mem.loadInt s.dmem (D + BitVec.ofNat 64 (4 * i)) 4 = some (di.toNat : Int))
    (hlp : Mem.loadInt s.dmem (D + BitVec.ofNat 64 (4 * pi)) 4 = some (dpi.toNat : Int)) :
    At 26 s (Post (if dpi = di then 30 else 97)
      { s.regs with rcx := .ofBitVec (di.setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hr15]; exact kread hli
    kstep 1
    case hread => tactic => knorm [hr9, hrax]; exact kread hlp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr9, hr15, hrax, ofInt_toNat32, sw32_64]
          by_cases h : dpi = di
          · subst h
            simp only [BitVec.sub_self, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Kraken.Effects.All]
            kfin
          · have h' : (di - dpi == 0#32) = false := by
              apply beq_eq_false_iff_ne.mpr; intro e; apply h; bv_omega
            simp only [h, h', Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 30-31: `vmark1_val >= 32000`? -/
theorem blk_cmp (s : MachineData) (val : BitVec 32) (hr13 : s.regs.r13.toBitVec = val.setWidth 64) :
    At 30 s (Post (if 32000 ≤ val.toInt then 84 else 32) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr13, sw32_64]
          rw [ge32' val 32000#32 _ 32000 rfl rfl]
          by_cases h : 32000 ≤ val.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All,
              Bool.false_eq_true]
            kfin

/-- Instruction 32: `++vmark1_val`. -/
theorem blk_inc (s : MachineData) (val : BitVec 32) (hr13 : s.regs.r13.toBitVec = val.setWidth 64) :
    At 32 s (Post 33 { s.regs with r13 := .ofBitVec ((val + 1).setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hr13, sw32_64]
      kfin

/-- Instructions 34-35 (`L18`): `di > 0`? -/
theorem blk_di (s : MachineData) (c : BitVec 32) (hrcx : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 33 s (Post (if c.toInt ≤ 0 then 78 else 36) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrcx, sw32_64, BitVec.and_self]
          rw [le0 c]
          by_cases h : c.toInt ≤ 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

end NautyVerified.Hybrid.IgAsm
