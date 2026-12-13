import SgBlocksI

/-!
# Blocks of `refine_sg_pure`: the median of nine's loads, the partition and its pushes

Instructions 581-639 (the loads of the median of nine) and 676-800 (the partition's scans and
swaps, the two `swapRun`s and the ordered pushes).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

variable [Kraken.WellFormedLayout sg]

/-- Instructions 582-587: `k(0)`, `k(1)`, `k(2)` in `eax`, `ebx`, `ecx`. -/
theorem blk_ld3b (s : MachineData) (R9 HITS : BitVec 64) (y0 y1 y2 : Nat) (w0 w1 w2 : BitVec 32)
    (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hl0 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * 0)) 4 = some ((BitVec.ofNat 32 y0).toNat : Int))
    (hw0 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y0)) 4 = some (w0.toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * 1)) 4 = some ((BitVec.ofNat 32 y1).toNat : Int))
    (hw1 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y1)) 4 = some (w1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * 2)) 4 = some ((BitVec.ofNat 32 y2).toNat : Int))
    (hw2 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y2)) 4 = some (w2.toNat : Int)) :
    At 581 s (Post 588
      { s.regs with rax := .ofBitVec (w0.setWidth 64), rbx := .ofBitVec (w1.setWidth 64),
                    rcx := .ofBitVec (w2.setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9]; refine kread' hl0 ?_; kaddr
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y0 hy0, ofInt_toNat32]; exact kread hw0
    kstep 1
    case hread => tactic => knorm [hr9]; refine kread' hl1 ?_; kaddr
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y1 hy1, ofInt_toNat32]; exact kread hw1
    kstep 1
    case hread => tactic => knorm [hr9]; refine kread' hl2 ?_; kaddr
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y2 hy2, ofInt_toNat32]; exact kread hw2
    kstep 0
    tactic =>
      knorm []
      kfin

/-- Instructions 606-614: `esi = eax`; `k(nn/2-1)`, `k(nn/2)`, `k(nn/2+1)` in `eax`, `ebx`, `ecx`. -/
theorem blk_ld3c (s : MachineData) (R9 HITS : BitVec 64) (nn y0 y1 y2 : Nat) (m w0 w1 w2 : BitVec 32)
    (h1 : 2 ≤ nn) (hnn : nn < 2 ^ 31) (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn) (hrax : s.regs.rax.toBitVec = m.setWidth 64)
    (hl0 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (nn / 2 - 1))) 4 = some ((BitVec.ofNat 32 y0).toNat : Int))
    (hw0 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y0)) 4 = some (w0.toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (nn / 2))) 4 = some ((BitVec.ofNat 32 y1).toNat : Int))
    (hw1 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y1)) 4 = some (w1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (nn / 2 + 1))) 4 = some ((BitVec.ofNat 32 y2).toNat : Int))
    (hw2 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y2)) 4 = some (w2.toNat : Int)) :
    At 605 s (Post 615
      { s.regs with rax := .ofBitVec (w0.setWidth 64), rbx := .ofBitVec (w1.setWidth 64),
                    rcx := .ofBitVec (w2.setWidth 64), rsi := .ofBitVec (m.setWidth 64),
                    rdx := .ofBitVec (BitVec.ofNat 64 (nn / 2)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af
      try intro of
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hr9, hr12, sw32_64', setWidth_ofNat nn (by omega), shr1' nn (by omega), shr1 nn (by omega)]
          refine kread' hl0 ?_; kaddr
        kstep 1
        case hread => tactic => knorm [hr11, signExtend_ofNat y0 hy0, ofInt_toNat32]; exact kread hw0
        kstep 1
        case hread => tactic =>
          knorm [hr9, hr12, sw32_64', setWidth_ofNat nn (by omega), shr1' nn (by omega), shr1 nn (by omega)]
          refine kread' hl1 ?_; kaddr
        kstep 1
        case hread => tactic => knorm [hr11, signExtend_ofNat y1 hy1, ofInt_toNat32]; exact kread hw1
        kstep 1
        case hread => tactic =>
          knorm [hr9, hr12, sw32_64', setWidth_ofNat nn (by omega), shr1' nn (by omega), shr1 nn (by omega)]
          refine kread' hl2 ?_; kaddr
        kstep 1
        case hread => tactic => knorm [hr11, signExtend_ofNat y2 hy2, ofInt_toNat32]; exact kread hw2
        kstep 0
        tactic =>
          knorm [hrax, hr12, sw32_64', setWidth_ofNat nn (by omega), shr1' nn (by omega), shr1 nn (by omega)]
          kfin

/-- Instructions 633-639: `ebp = eax`; `k(nn-3)`, `k(nn-2)`, `k(nn-1)` in `eax`, `ebx`, `ecx`. -/
theorem blk_ld3d (s : MachineData) (R9 HITS : BitVec 64) (nn y0 y1 y2 : Nat) (m w0 w1 w2 : BitVec 32)
    (h1 : 3 ≤ nn) (hnn : nn < 2 ^ 31) (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn) (hrax : s.regs.rax.toBitVec = m.setWidth 64)
    (hl0 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (nn - 3))) 4 = some ((BitVec.ofNat 32 y0).toNat : Int))
    (hw0 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y0)) 4 = some (w0.toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (nn - 2))) 4 = some ((BitVec.ofNat 32 y1).toNat : Int))
    (hw1 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y1)) 4 = some (w1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (nn - 1))) 4 = some ((BitVec.ofNat 32 y2).toNat : Int))
    (hw2 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y2)) 4 = some (w2.toNat : Int)) :
    At 632 s (Post 640
      { s.regs with rax := .ofBitVec (w0.setWidth 64), rbx := .ofBitVec (w1.setWidth 64),
                    rcx := .ofBitVec (w2.setWidth 64), rbp := .ofBitVec (m.setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hr9, hr12]; refine kread' hl0 ?_; kaddr
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y0 hy0, ofInt_toNat32]; exact kread hw0
    kstep 1
    case hread => tactic => knorm [hr9, hr12]; refine kread' hl1 ?_; kaddr
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y1 hy1, ofInt_toNat32]; exact kread hw1
    kstep 1
    case hread => tactic => knorm [hr9, hr12]; refine kread' hl2 ?_; kaddr
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y2 hy2, ofInt_toNat32]; exact kread hw2
    kstep 0
    tactic =>
      knorm [hrax, sw32_64']
      kfin

end NautyVerified.Hybrid.SgAsm
