import IgBlocksB

/-!
# Blocks of `isautom_sg_core`: the test loop, the row step and the exits

`59` `L13` (parity), `62` (the odd first test), `65`, `68` `L14` (two tests), `73`, `75`,
`78` `L9` (the next row), `82` (the result 1), `97` `L10` (the result 0), `99` `L7` (store
`val`, restore, return).
-/

namespace NautyVerified.Hybrid.IgAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

theorem sub16_beq (x T : BitVec 16) : (x - T == 0#16) = decide (x = T) := by
  by_cases h : x = T
  · subst h; simp
  · have : x - T ≠ 0#16 := fun e => h (by bv_omega)
    simp [this, h]

variable [Kraken.WellFormedLayout ig]

/-- Instructions 60-61 (`L13`): `di` even? -/
theorem blk_tpar (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 c) :
    At 59 s (Post (if c % 2 = 0 then 68 else 62) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr14]
          rw [and1 c (by omega)]
          by_cases h : c % 2 = 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 62-64: `mark[e[q]] != val`? -/
theorem blk_t1 (s : MachineData) (Q M : BitVec 64) (T x : BitVec 16) (ex : Nat) (hex : ex < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = Q) (hrbx : s.regs.rbx.toBitVec = M) (hT : s.regs.r13.toBitVec.setWidth 16 = T)
    (hle : Mem.loadInt s.dmem Q 4 = some ((BitVec.ofNat 32 ex).toNat : Int))
    (hlm : Mem.loadInt s.dmem (M + BitVec.ofNat 64 (2 * ex)) 2 = some (x.toNat : Int)) :
    At 62 s (Post (if x = T then 65 else 97) { s.regs with rdi := .ofBitVec (BitVec.ofNat 64 ex) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi]; exact kread hle
    kstep 1
    case hread => tactic => knorm [hrbx, ofInt_toNat32, signExtend_ofNat ex hex]; exact kread hlm
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrsi, hrbx, ofInt_toNat32, signExtend_ofNat ex hex, ofNat16_u64, hT]
          rw [sub16_beq]
          by_cases h : x = T
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 65-67: `q += 1`, `--c = 0`? -/
theorem blk_t1b (s : MachineData) (Q : BitVec 64) (c : Nat) (hc1 : 1 ≤ c) (hc : c < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = Q) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 c) :
    At 65 s (Post (if c - 1 = 0 then 78 else 68)
      { s.regs with rsi := .ofBitVec (Q + 4), r14 := .ofBitVec (BitVec.ofNat 64 (c - 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrsi, hr14, setWidth_ofNat c (by omega), dec32 c hc1 (by omega), setWidth_ofNat' (c - 1) (by omega)]
          rw [beq32 (c - 1) (by omega)]
          by_cases h : c - 1 = 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 69-72 (`L14`): `mark[e[q]] != val`? -/
theorem blk_t2a (s : MachineData) (Q M : BitVec 64) (T x : BitVec 16) (ex0 ex1 : Nat) (hex0 : ex0 < 2 ^ 31)
    (hex1 : ex1 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = Q) (hrbx : s.regs.rbx.toBitVec = M) (hT : s.regs.r13.toBitVec.setWidth 16 = T)
    (hle0 : Mem.loadInt s.dmem Q 4 = some ((BitVec.ofNat 32 ex0).toNat : Int))
    (hle1 : Mem.loadInt s.dmem (Q + 4#64) 4 = some ((BitVec.ofNat 32 ex1).toNat : Int))
    (hlm : Mem.loadInt s.dmem (M + BitVec.ofNat 64 (2 * ex0)) 2 = some (x.toNat : Int)) :
    At 68 s (Post (if x = T then 73 else 97)
      { s.regs with rdi := .ofBitVec (BitVec.ofNat 64 ex0), rax := .ofBitVec (BitVec.ofNat 64 ex1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi]; exact kread hle0
    kstep 1
    case hread => tactic => knorm [hrsi]; exact kread hle1
    kstep 1
    case hread => tactic => knorm [hrbx, ofInt_toNat32, signExtend_ofNat ex0 hex0]; exact kread hlm
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrsi, hrbx, ofInt_toNat32, signExtend_ofNat ex0 hex0, signExtend_ofNat ex1 hex1, ofNat16_u64, hT]
          rw [sub16_beq]
          by_cases h : x = T
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 73-74: `mark[e[q+1]] != val`? -/
theorem blk_t2b (s : MachineData) (M : BitVec 64) (T x : BitVec 16) (ex : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 ex) (hrbx : s.regs.rbx.toBitVec = M)
    (hT : s.regs.r13.toBitVec.setWidth 16 = T)
    (hlm : Mem.loadInt s.dmem (M + BitVec.ofNat 64 (2 * ex)) 2 = some (x.toNat : Int)) :
    At 73 s (Post (if x = T then 75 else 97) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hrax]; exact kread hlm
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hrbx, ofNat16_u64, hT]
          rw [sub16_beq]
          by_cases h : x = T
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 75-77: `q += 2`, `(c -= 2) = 0`? -/
theorem blk_t2c (s : MachineData) (Q : BitVec 64) (c : Nat) (hc2 : 2 ≤ c) (hc : c < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = Q) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 c) :
    At 75 s (Post (if c - 2 = 0 then 78 else 68)
      { s.regs with rsi := .ofBitVec (Q + 8), r14 := .ofBitVec (BitVec.ofNat 64 (c - 2)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrsi, hr14, setWidth_ofNat c (by omega), sub2_32 c hc2 (by omega), setWidth_ofNat' (c - 2) (by omega)]
          rw [beq32 (c - 2) (by omega)]
          by_cases h : c - 2 = 0
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 79-81 (`L9`): `++i != n`? -/
theorem blk_next (s : MachineData) (i n : Nat) (hi : i < n) (hn : n < 2 ^ 31)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n) :
    At 78 s (Post (if i + 1 = n then 82 else 20)
      { s.regs with r15 := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, hrbp, show BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) by rw [BitVec.ofNat_add]; rfl,
            sub_beq_zero (i + 1) n (by omega) (by omega)]
          by_cases h : i + 1 = n
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 82-83: the result 1. -/
theorem blk_true (s : MachineData) :
    At 82 s (Post 99 { s.regs with rax := .ofBitVec 1 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instruction 98 (`L10`): the result 0. -/
theorem blk_false (s : MachineData) :
    At 97 s (Post 99 { s.regs with rax := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 100-108 (`L7`): store `val`, restore the callee-saved registers, return. -/
theorem blk_ret (s : MachineData) (A : BitVec 64) (W : BitVec 32) (b0 b1 b2 b3 b4 b5 : BitVec 64)
    (ra : _root_.Int64)
    (hz6 : s.zmms.zmm6 = vx A) (hW : s.regs.r13.toBitVec.setWidth 32 = W)
    (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1) (hz2 : s.zmms.zmm2 = vx b2)
    (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4) (hz5 : s.zmms.zmm5 = vx b5)
    (hmap : (Mem.loadInt s.dmem (A + 56#64) 4).isSome)
    (hret : Mem.loadInt (Mem.storeInt s.dmem (A + 56#64) 4 W.toInt) s.regs.rsp.toBitVec 8 =
      some (ra.toBitVec.toNat : Int)) :
    At 99 s (fun u => u.pc = ra ∧
      u.data.regs = { s.regs with
        rdi := .ofBitVec A, rbx := .ofBitVec b0, rbp := .ofBitVec b1, r12 := .ofBitVec b2,
        r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = Mem.storeInt s.dmem (A + 56#64) 4 W.toInt ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 2
    case mapped => tactic => knorm [hz6, vx_low]; exact hmap
    kstep 7
    case hread => tactic => knorm [hz6, vx_low, ofNat_toNat_u64, hW]; exact kread hret
    kstep 0
    tactic =>
      knorm [hz6, hz0, hz1, hz2, hz3, hz4, hz5, vx_low, ofNat_toNat_u64, hW]
      refine done_ret rfl ?_
      simp only [Reg64s.mk.injEq, true_and, and_true]
      all_goals (and_intros <;> first | rfl | (apply uint64_ext; simp only [UInt64.toBitVec_ofBitVec]; bv_omega))

end NautyVerified.Hybrid.IgAsm
