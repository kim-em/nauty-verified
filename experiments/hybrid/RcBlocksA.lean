import RcMem

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem sar1 (n : Nat) (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n).sshiftRight 1 = BitVec.ofNat 64 (n / 2) := by
  rw [BitVec.sshiftRight_eq_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega

/-- The save area after the entry: `save[0] = ra` and the six callee-saved registers of `r`
    at `A + 88, ..., A + 136`. -/
def saveMem (m : DataMem) (A ra : BitVec 64) (r : Reg64s) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m
    (A + 88#64) 8 ra.toInt) (A + 96#64) 8 r.rbx.toBitVec.toInt) (A + 104#64) 8 r.rbp.toBitVec.toInt)
    (A + 112#64) 8 r.r12.toBitVec.toInt) (A + 120#64) 8 r.r13.toBitVec.toInt)
    (A + 128#64) 8 r.r14.toBitVec.toInt) (A + 136#64) 8 r.r15.toBitVec.toInt

variable [Kraken.WellFormedLayout rc]

set_option maxRecDepth 20000 in
theorem blk_entry (s : MachineData) (A ra CNT WP BK : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (hra : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toNat : Int))
    (h88 : (Mem.loadInt s.dmem (A + 88#64) 8).isSome) (h96 : (Mem.loadInt s.dmem (A + 96#64) 8).isSome)
    (h104 : (Mem.loadInt s.dmem (A + 104#64) 8).isSome) (h112 : (Mem.loadInt s.dmem (A + 112#64) 8).isSome)
    (h120 : (Mem.loadInt s.dmem (A + 120#64) 8).isSome) (h128 : (Mem.loadInt s.dmem (A + 128#64) 8).isSome)
    (h136 : (Mem.loadInt s.dmem (A + 136#64) 8).isSome)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (CNT.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (WP.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (BK.toNat : Int)) :
    At 0 s (Post 23
      { s.regs with
          rax := .ofBitVec 0, rbx := .ofBitVec A, rcx := .ofBitVec 0, rdx := .ofBitVec BK,
          rsi := .ofBitVec WP, rdi := .ofBitVec CNT, r8 := .ofBitVec (BitVec.ofNat 64 (n / 2)),
          r15 := .ofBitVec (BitVec.ofNat 64 n) }
      s.zmms (saveMem s.dmem A ra s.regs) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm []; exact kread hra
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store h96 _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store h104 _ _ _) _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store (mapped_store h112 _ _ _) _ _ _) _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store (mapped_store (mapped_store h120 _ _ _) _ _ _) _ _ _) _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store (mapped_store (mapped_store (mapped_store h128 _ _ _) _ _ _) _ _ _) _ _ _) _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store (mapped_store (mapped_store (mapped_store (mapped_store h136 _ _ _) _ _ _) _ _ _) _ _ _) _ _ _) _ _ _
    kstep 2
    case hread => tactic =>
      knorm [hA]
      simp (disch := decide) only [load_store_off']
      exact kread h80
    kstep 1
    case hread => tactic =>
      knorm [hA]
      simp (disch := decide) only [load_store_off']
      exact kread h32
    kstep 1
    case hread => tactic =>
      knorm [hA]
      simp (disch := decide) only [load_store_off']
      exact kread h64
    kstep 1
    case hread => tactic =>
      knorm [hA]
      simp (disch := decide) only [load_store_off']
      exact kread h56
    kstep 3
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 2
        tactic =>
          knorm [hA, BitVec.xor_self, BitVec.setWidth_zero, signExtend_ofNat n hn, sar1 n (by omega)]
          kfin

end NautyVerified.Hybrid.RcAsm
