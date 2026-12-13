import TrivStep

/-!
# Blocks of `refine_trivial`: entry and the cell test

Each lemma runs one straight-line block (up to its branch) and states the exact
machine data it ends in. Instruction numbers are positions in `trivProgram`
(labels count).
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000

variable [Kraken.WellFormedLayout triv]

/-- `1 << 63`, bit 0 of a set word. -/
abbrev top : BitVec 64 := 0x8000000000000000#64

set_option maxRecDepth 20000 in
/-- Instructions 1-23: park the callee-saved registers and `longcode`, load the loop
    constants, `posp = bucket + 4 (n + 2)`, `gptr = g + 8 (lab[split1] m)`,
    `cell1 = prev = 0`. -/
theorem blk_entry (s : MachineData) (A g lab bk cnt : BitVec 64) (lc : BitVec 64) (lv : BitVec 32)
    (m n sp v : Nat) (hm : m < 2 ^ 31) (hn : n < 2 ^ 31) (hsp : sp < 2 ^ 31) (hv : v < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 8 = some (lc.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (lab.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (bk.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (cnt.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 4 = some (lv.toNat : Int))
    (h68 : Mem.loadInt s.dmem (A + 68#64) 4 = some ((BitVec.ofNat 32 sp).toNat : Int))
    (hl : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * sp)) 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (h60 : Mem.loadInt s.dmem (A + 60#64) 4 = some ((BitVec.ofNat 32 m).toNat : Int))
    (h0 : Mem.loadInt s.dmem A 8 = some (g.toNat : Int)) :
    At 0 s (Post 24
      { s.regs with
          rax := .ofBitVec g, rbx := .ofBitVec cnt, rdx := .ofBitVec (lv.setWidth 64),
          rsi := .ofBitVec 0, r8 := .ofBitVec 0, r10 := .ofBitVec lab,
          r11 := .ofBitVec (bk + BitVec.ofNat 64 (4 * (n + 2))),
          r12 := .ofBitVec (g + BitVec.ofNat 64 (8 * (m * v))), r13 := .ofBitVec top }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec,
          zmm4 := vx s.regs.r14.toBitVec, zmm5 := vx s.regs.r15.toBitVec,
          zmm12 := vx lc }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 7
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 2
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h48
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h64
    kstep 2
    case hread => tactic => knorm [hA]; exact kread h32
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 2
    case hread => tactic => knorm [hA]; exact kread h68
    kstep 1
    case hread => tactic =>
      knorm [hA, ofInt_toNat32, BitVec.ofInt_natCast, signExtend_ofNat sp hsp]
      exact kread hl
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h60
    kstep 2
    case hread => tactic => knorm [hA]; exact kread h0
    kstep 3
    tactic =>
      knorm [hA, ofInt_toNat, ofInt_toNat32, BitVec.ofInt_natCast, signExtend_ofNat m hm, signExtend_ofNat n hn,
        signExtend_ofNat v hv, BitVec.xor_self, BitVec.setWidth_zero,
        show BitVec.ofInt 64 (8 : Int64).toInt = 8#64 by decide]
      refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
      simp only [Reg64s.mk.injEq, true_and, and_true]
      and_intros <;> apply uint64_ext <;>
        simp only [UInt64.toBitVec_ofBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)] <;> bv_omega

end NautyVerified.Hybrid.TrivAsm
