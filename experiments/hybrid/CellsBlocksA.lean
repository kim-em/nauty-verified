import CellsStep

/-!
# Blocks of `refine_cells`: entry, cell search, member loop

Each lemma runs one straight-line block (up to its branch) and states the exact
machine data it ends in.
-/

namespace NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000

variable [Kraken.WellFormedLayout cells]

set_option maxRecDepth 20000 in
/-- Instructions 1-23: park the callee-saved registers and load the loop constants; `cell1 = 0`;
    jump to the scan for the ends flag (`.Lscan`, instruction 231). -/
theorem blk_entry (s : MachineData) (A lab cnt bucket g ws : BitVec 64) (lc : BitVec 64) (m wlo wn : Nat)
    (hm : m < 2 ^ 31) (hwlo : wlo < 2 ^ 31) (hwn : wn < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h104 : Mem.loadInt s.dmem (A + 104#64) 8 = some (lc.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (lab.toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (cnt.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (bucket.toNat : Int))
    (h76 : Mem.loadInt s.dmem (A + 76#64) 4 = some ((BitVec.ofNat 32 m).toNat : Int))
    (h84 : Mem.loadInt s.dmem (A + 84#64) 4 = some ((BitVec.ofNat 32 wlo).toNat : Int))
    (h88 : Mem.loadInt s.dmem (A + 88#64) 4 = some ((BitVec.ofNat 32 wn).toNat : Int))
    (h0 : Mem.loadInt s.dmem A 8 = some (g.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (ws.toNat : Int)) :
    At 0 s (Post 231
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (wlo + wn)), rbx := .ofBitVec cnt,
          r8 := .ofBitVec 0, r10 := .ofBitVec lab,
          r11 := .ofBitVec (g + BitVec.ofNat 64 (8 * (wlo + wn))), r12 := .ofBitVec (BitVec.ofNat 64 m),
          r13 := .ofBitVec (ws + BitVec.ofNat 64 (8 * (wlo + wn))),
          r14 := .ofBitVec (-BitVec.ofNat 64 wn), r15 := .ofBitVec bucket }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec,
          zmm4 := vx s.regs.r14.toBitVec, zmm5 := vx s.regs.r15.toBitVec, zmm6 := vx A,
          zmm12 := vx lc }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 8
    case hread => tactic => knorm [hA]; exact kread h104
    kstep 2
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h32
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h76
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h84
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h88
    kstep 2
    case hread => tactic => knorm [hA]; exact kread h0
    kstep 2
    case hread => tactic => knorm [hA]; exact kread h48
    kstep 4
    tactic =>
      knorm [hA, ofInt_toNat, sext_ofInt m hm, sext_ofInt wlo hwlo, sext_ofInt wn hwn,
        BitVec.xor_self, BitVec.setWidth_zero, BitVec.ofInt_natCast, signExtend_ofNat m hm,
        signExtend_ofNat wlo hwlo, signExtend_ofNat wn hwn]
      refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
      simp only [Reg64s.mk.injEq, true_and, and_true]
      and_intros <;> apply uint64_ext <;> simp only [UInt64.toBitVec_ofBitVec] <;>
        (try rw [BitVec.ofNat_add]) <;> bv_omega
end NautyVerified.Hybrid.CellsAsm
