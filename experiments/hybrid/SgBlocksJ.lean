import SgBlocksI

/-!
# Blocks of `refine_sg_pure`: the median of nine's loads, the partition and its pushes

Instructions 584-642 (the loads of the median of nine) and 679-803 (the partition's scans and
swaps, the two `swapRun`s and the ordered pushes).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem i64n1 : BitVec.ofInt 64 (-1 : Int64).toInt = 0#64 - 1#64 := by decide

variable [Kraken.WellFormedLayout sg]

/-- Instructions 585-590: `k(0)`, `k(1)`, `k(2)` in `eax`, `ebx`, `ecx`. -/
theorem blk_ld3b (s : MachineData) (R9 HITS : BitVec 64) (y0 y1 y2 : Nat) (w0 w1 w2 : BitVec 32)
    (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hl0 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * 0)) 4 = some ((BitVec.ofNat 32 y0).toNat : Int))
    (hw0 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y0)) 4 = some (w0.toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * 1)) 4 = some ((BitVec.ofNat 32 y1).toNat : Int))
    (hw1 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y1)) 4 = some (w1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * 2)) 4 = some ((BitVec.ofNat 32 y2).toNat : Int))
    (hw2 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y2)) 4 = some (w2.toNat : Int)) :
    At 584 s (Post 591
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

/-- Instructions 609-617: `esi = eax`; `k(nn/2-1)`, `k(nn/2)`, `k(nn/2+1)` in `eax`, `ebx`, `ecx`. -/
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
    At 608 s (Post 618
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

/-- Instructions 636-642: `ebp = eax`; `k(nn-3)`, `k(nn-2)`, `k(nn-1)` in `eax`, `ebx`, `ecx`. -/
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
    At 635 s (Post 643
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

/-! ## The partition (instructions 679-722) -/

/-- Instructions 679-682: `xa = xb = 0`, `xc = xd = nn - 1`. -/
theorem blk_p0 (s : MachineData) (nn : Nat) (h1 : 1 ≤ nn) (hnn : nn < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn) :
    At 678 s (Post 683
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 0), rbx := .ofBitVec (BitVec.ofNat 64 0),
                    rcx := .ofBitVec (BitVec.ofNat 64 (nn - 1)), rdx := .ofBitVec (BitVec.ofNat 64 (nn - 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm [hr12, BitVec.xor_self, sw32_64', i64n1]
      kfin

/-- Instructions 684-685: `xb > xc`? (to the right scan) -/
theorem blk_sl1 (s : MachineData) (b : Nat) (c : BitVec 32) (hb : b < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b) (hrcx : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 683 s (Post (if c.toInt < b then 698 else 686) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, hrcx, sw32_64', setWidth_ofNat b (by omega)]
          rw [g32' _ _ _ _ rfl rfl, toInt_ofNat32 b hb]
          by_cases h : c.toInt < b
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 686-690: `y = lab[x0+xb]`, `w = hits[y]`; `w > v`? `w != v`? -/
theorem blk_sl2 (s : MachineData) (R9 HITS : BitVec 64) (b y : Nat) (v w : BitVec 32) (hb : b < 2 ^ 31)
    (hy : y < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b) (hrsi : s.regs.rsi.toBitVec = v.setWidth 64)
    (hl : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * b)) 4 = some ((BitVec.ofNat 32 y).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4 = some (w.toNat : Int)) :
    At 686 s (Post (if v.toInt < w.toInt then 698 else if w = v then 691 else 695)
      { s.regs with r10 := .ofBitVec (BitVec.ofNat 64 y), r15 := .ofBitVec (w.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrbx]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y hy, ofInt_toNat32]; exact kread hw
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrsi, sw32_64', signExtend_ofNat y hy]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : v.toInt < w.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            sym =>
              kstep 1
              tactic =>
                knorm [sub_beq0]
                by_cases h2 : w = v
                · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true, Bool.false_eq_true]
                  kfin
                · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.not_false]
                  kfin

/-- Instructions 691-694: `lab[x0+xb] = lab[x0+xa]; lab[x0+xa] = y; ++xa`. -/
theorem blk_sl3 (s : MachineData) (R9 : BitVec 64) (a b y : Nat) (z : BitVec 32) (ha : a + 1 < 2 ^ 31)
    (hb : b < 2 ^ 31) (hy : y < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 y)
    (hz : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * a)) 4 = some (z.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * b)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (R9 + BitVec.ofNat 64 (4 * b)) 4 z.toInt)
      (R9 + BitVec.ofNat 64 (4 * a)) 4).isSome) :
    At 691 s (Post 695
      { s.regs with rbp := .ofBitVec (z.setWidth 64), rax := .ofBitVec (BitVec.ofNat 64 (a + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (R9 + BitVec.ofNat 64 (4 * b)) 4 z.toInt)
        (R9 + BitVec.ofNat 64 (4 * a)) 4 (BitVec.ofNat 32 y).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrax]; exact kread hz
    kstep 1
    case mapped => tactic => knorm [hr9, hrbx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr9, hrax, hrbx, sw32_64']; exact hm2
    kstep 1
    tactic =>
      knorm [hr9, hrax, hrbx, hr10, sw32_64', setWidth_ofNat y (by omega), setWidth_ofNat a (by omega), succ32,
        setWidth_ofNat' (a + 1) (by omega)]
      kfin

/-- Instructions 695-697: `++xb`, back to the left scan. -/
theorem blk_sl4 (s : MachineData) (b : Nat) (hb : b + 1 < 2 ^ 31) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b) :
    At 695 s (Post 683 { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (b + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbx, setWidth_ofNat b (by omega), succ32, setWidth_ofNat' (b + 1) (by omega)]
      kfin

/-- Instructions 699-700: `xc < xb`? (to the swap test) -/
theorem blk_sr1 (s : MachineData) (b : Nat) (c : BitVec 32) (hb : b < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b) (hrcx : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 698 s (Post (if c.toInt < b then 713 else 701) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, hrcx, sw32_64', setWidth_ofNat b (by omega)]
          rw [l32' _ _ _ _ rfl rfl, toInt_ofNat32 b hb]
          by_cases h : c.toInt < b
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 701-705: `y = lab[x0+xc]`, `w = hits[y]`; `w < v`? `w != v`? -/
theorem blk_sr2 (s : MachineData) (R9 HITS : BitVec 64) (c y : Nat) (v w : BitVec 32) (hc : c < 2 ^ 31)
    (hy : y < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hrsi : s.regs.rsi.toBitVec = v.setWidth 64)
    (hl : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 y).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4 = some (w.toNat : Int)) :
    At 701 s (Post (if w.toInt < v.toInt then 713 else if w = v then 706 else 710)
      { s.regs with r10 := .ofBitVec (BitVec.ofNat 64 y), r15 := .ofBitVec (w.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrcx]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y hy, ofInt_toNat32]; exact kread hw
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrsi, sw32_64', signExtend_ofNat y hy]
          rw [l32' _ _ _ _ rfl rfl]
          by_cases h : w.toInt < v.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            sym =>
              kstep 1
              tactic =>
                knorm [sub_beq0]
                by_cases h2 : w = v
                · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true, Bool.false_eq_true]
                  kfin
                · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.not_false]
                  kfin

/-- Instructions 706-709: `lab[x0+xc] = lab[x0+xd]; lab[x0+xd] = y; --xd`. -/
theorem blk_sr3 (s : MachineData) (R9 : BitVec 64) (c d y : Nat) (z : BitVec 32) (hc : c < 2 ^ 31)
    (hd : d < 2 ^ 31) (hy : y < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 y)
    (hz : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * d)) 4 = some (z.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * c)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (R9 + BitVec.ofNat 64 (4 * c)) 4 z.toInt)
      (R9 + BitVec.ofNat 64 (4 * d)) 4).isSome) :
    At 706 s (Post 710
      { s.regs with rbp := .ofBitVec (z.setWidth 64), rdx := .ofBitVec ((BitVec.ofNat 32 d - 1#32).setWidth 64) }
      s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (R9 + BitVec.ofNat 64 (4 * c)) 4 z.toInt)
        (R9 + BitVec.ofNat 64 (4 * d)) 4 (BitVec.ofNat 32 y).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrdx]; exact kread hz
    kstep 1
    case mapped => tactic => knorm [hr9, hrcx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr9, hrcx, hrdx, sw32_64']; exact hm2
    kstep 1
    tactic =>
      knorm [hr9, hrcx, hrdx, hr10, sw32_64', setWidth_ofNat y (by omega), setWidth_ofNat d (by omega)]
      kfin

/-- Instructions 710-712: `--xc`, back to the right scan. -/
theorem blk_sr4 (s : MachineData) (c : BitVec 32) (hrcx : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 710 s (Post 698 { s.regs with rcx := .ofBitVec ((c - 1#32).setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, sw32_64']
      kfin

/-- Instructions 714-715: `xb > xc`? (out of the partition loop) -/
theorem blk_ps (s : MachineData) (b : Nat) (c : BitVec 32) (hb : b < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b) (hrcx : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 713 s (Post (if c.toInt < b then 723 else 716) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, hrcx, sw32_64', setWidth_ofNat b (by omega)]
          rw [g32' _ _ _ _ rfl rfl, toInt_ofNat32 b hb]
          by_cases h : c.toInt < b
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 716-722: `swap(lab[x0+xb], lab[x0+xc]); ++xb; --xc`, back to the left scan. -/
theorem blk_pw (s : MachineData) (R9 : BitVec 64) (b c : Nat) (z1 z2 : BitVec 32) (hb : b + 1 < 2 ^ 31)
    (hc : c < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hz1 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * b)) 4 = some (z1.toNat : Int))
    (hz2 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * c)) 4 = some (z2.toNat : Int))
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (R9 + BitVec.ofNat 64 (4 * b)) 4 z2.toInt)
      (R9 + BitVec.ofNat 64 (4 * c)) 4).isSome) :
    At 716 s (Post 683
      { s.regs with r10 := .ofBitVec (z1.setWidth 64), rbp := .ofBitVec (z2.setWidth 64),
                    rbx := .ofBitVec (BitVec.ofNat 64 (b + 1)),
                    rcx := .ofBitVec ((BitVec.ofNat 32 c - 1#32).setWidth 64) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (R9 + BitVec.ofNat 64 (4 * b)) 4 z2.toInt)
        (R9 + BitVec.ofNat 64 (4 * c)) 4 z1.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrbx]; exact kread hz1
    kstep 1
    case hread => tactic => knorm [hr9, hrcx]; exact kread hz2
    kstep 1
    case mapped => tactic => knorm [hr9, hrbx]; rw [hz1]; rfl
    kstep 1
    case mapped => tactic => knorm [hr9, hrbx, hrcx, sw32_64']; exact hm2
    kstep 3
    tactic =>
      knorm [hr9, hrbx, hrcx, sw32_64', setWidth_ofNat b (by omega), setWidth_ofNat c (by omega), succ32,
        setWidth_ofNat' (b + 1) (by omega)]
      kfin

end NautyVerified.Hybrid.SgAsm
