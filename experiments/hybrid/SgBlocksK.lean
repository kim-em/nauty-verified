import SgBlocksJ

/-!
# Blocks of `refine_sg_pure`: after the partition (instructions 769-849)

The run lengths, the two `swapRun`s and the ordered pushes of the two outer segments.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

variable [Kraken.WellFormedLayout sg]

/-- Instructions 770-789: `ba = xb - xa`, `s1 = min(xa, ba)`, `dc = xd - xc`, `s2 = min(dc, nn-1-xd)`;
    `nn`, `x0` in `xmm7`, `xmm6`; the second run's base `x0 + xb - s1`; `i = 0`. -/
theorem blk_pq (s : MachineData) (R9 : BitVec 64) (a b nn dc e : Nat) (c d : BitVec 32) (hab : a ≤ b)
    (hb : b < 2 ^ 31) (hnn : nn < 2 ^ 31) (hdc : dc < 2 ^ 31) (he : e < 2 ^ 31)
    (hdc' : d - c = BitVec.ofNat 32 dc) (he' : BitVec.ofNat 32 nn - 1 - d = BitVec.ofNat 32 e)
    (hr9 : s.regs.r9.toBitVec = R9) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b) (hrcx : s.regs.rcx.toBitVec = c.setWidth 64)
    (hrdx : s.regs.rdx.toBitVec = d.setWidth 64) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn) :
    At 769 s (Post 790
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (b - a)),
                    rsi := .ofBitVec (BitVec.ofNat 64 (if b - a > a then a else b - a)),
                    rdx := .ofBitVec (BitVec.ofNat 64 (if dc > e then e else dc)),
                    rcx := .ofBitVec (BitVec.ofNat 64 dc),
                    r10 := .ofBitVec (R9 + BitVec.ofNat 64 (4 * (b - (if b - a > a then a else b - a)))),
                    rax := .ofBitVec (BitVec.ofNat 64 0) }
      { s.zmms with zmm7 := vx (BitVec.ofNat 64 nn), zmm6 := vx s.regs.r14.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 20
    tactic =>
      knorm [hr9, hrax, hrbx, hrcx, hrdx, hr12, sw32_64', BitVec.xor_self, setWidth_ofNat a (by omega),
        setWidth_ofNat b (by omega), setWidth_ofNat nn (by omega), sub32 b a hab (by omega), hdc', he']
      rw [g32' _ _ _ _ rfl rfl, g32' _ _ _ _ rfl rfl]
      simp only [toInt_ofNat32 dc hdc, toInt_ofNat32 e he, toInt_ofNat32 a (by omega),
        toInt_ofNat32 (b - a) (by omega), dlt_nat, decide_eq_true_eq]
      by_cases q1 : a < b - a <;> by_cases q2 : e < dc <;>
        simp only [q1, q2, ↓reduceIte] <;> kfin

/-- Instructions 791-792: `i >= s1`? (the first `swapRun`) -/
theorem blk_swc1 (s : MachineData) (i k : Nat) (hi : i < 2 ^ 31) (hk : k < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hk' : s.regs.rsi.toBitVec = BitVec.ofNat 64 k) :
    At 790 s (Post (if k ≤ i then 799 else 793) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hk', setWidth_ofNat i (by omega), setWidth_ofNat k (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 i hi, toInt_ofNat32 k hk, dle_nat]
          by_cases h : k ≤ i
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 793-798: `swap(lab[x0+i], lab[q+i]); ++i` (the first `swapRun`). -/
theorem blk_swb1 (s : MachineData) (P Q : BitVec 64) (i : Nat) (z1 z2 : BitVec 32) (hi : i + 1 < 2 ^ 31)
    (hp : s.regs.r9.toBitVec = P) (hq : s.regs.r10.toBitVec = Q) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hz1 : Mem.loadInt s.dmem (P + BitVec.ofNat 64 (4 * i)) 4 = some (z1.toNat : Int))
    (hz2 : Mem.loadInt s.dmem (Q + BitVec.ofNat 64 (4 * i)) 4 = some (z2.toNat : Int))
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (P + BitVec.ofNat 64 (4 * i)) 4 z2.toInt)
      (Q + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 793 s (Post 790
      { s.regs with r12 := .ofBitVec (z1.setWidth 64), r14 := .ofBitVec (z2.setWidth 64),
                    rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (P + BitVec.ofNat 64 (4 * i)) 4 z2.toInt)
        (Q + BitVec.ofNat 64 (4 * i)) 4 z1.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hp, hrax]; exact kread hz1
    kstep 1
    case hread => tactic => knorm [hq, hrax]; exact kread hz2
    kstep 1
    case mapped => tactic => knorm [hp, hrax]; rw [hz1]; rfl
    kstep 1
    case mapped => tactic => knorm [hp, hq, hrax, sw32_64']; exact hm2
    kstep 2
    tactic =>
      knorm [hp, hq, hrax, sw32_64', setWidth_ofNat i (by omega), succ32, setWidth_ofNat' (i + 1) (by omega)]
      kfin

/-- Instructions 806-807: `i >= s2`? (the second `swapRun`) -/
theorem blk_swc2 (s : MachineData) (i k : Nat) (hi : i < 2 ^ 31) (hk : k < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hk' : s.regs.rdx.toBitVec = BitVec.ofNat 64 k) :
    At 805 s (Post (if k ≤ i then 814 else 808) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hk', setWidth_ofNat i (by omega), setWidth_ofNat k (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 i hi, toInt_ofNat32 k hk, dle_nat]
          by_cases h : k ≤ i
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 808-813: `swap(lab[p+i], lab[q+i]); ++i` (the second `swapRun`). -/
theorem blk_swb2 (s : MachineData) (P Q : BitVec 64) (i : Nat) (z1 z2 : BitVec 32) (hi : i + 1 < 2 ^ 31)
    (hp : s.regs.rsi.toBitVec = P) (hq : s.regs.r10.toBitVec = Q) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hz1 : Mem.loadInt s.dmem (P + BitVec.ofNat 64 (4 * i)) 4 = some (z1.toNat : Int))
    (hz2 : Mem.loadInt s.dmem (Q + BitVec.ofNat 64 (4 * i)) 4 = some (z2.toNat : Int))
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (P + BitVec.ofNat 64 (4 * i)) 4 z2.toInt)
      (Q + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 808 s (Post 805
      { s.regs with r12 := .ofBitVec (z1.setWidth 64), r14 := .ofBitVec (z2.setWidth 64),
                    rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (P + BitVec.ofNat 64 (4 * i)) 4 z2.toInt)
        (Q + BitVec.ofNat 64 (4 * i)) 4 z1.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hp, hrax]; exact kread hz1
    kstep 1
    case hread => tactic => knorm [hq, hrax]; exact kread hz2
    kstep 1
    case mapped => tactic => knorm [hp, hrax]; rw [hz1]; rfl
    kstep 1
    case mapped => tactic => knorm [hp, hq, hrax, sw32_64']; exact hm2
    kstep 2
    tactic =>
      knorm [hp, hq, hrax, sw32_64', setWidth_ofNat i (by omega), succ32, setWidth_ofNat' (i + 1) (by omega)]
      kfin

/-- Instructions 819-820: `ba <= 1`? -/
theorem blk_c1a (s : MachineData) (k : Nat) (hk : k < 2 ^ 31) (hr : s.regs.rbp.toBitVec = BitVec.ofNat 64 k) :
    At 819 s (Post (if k ≤ 1 then 824 else 821) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr, setWidth_ofNat k (by omega)]
          rw [le32' _ _ _ _ rfl (show (1#32).toInt = 1 from rfl), toInt_ofNat32 _ hk, dle1]
          by_cases h : k ≤ 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 825-826: `dc <= 1`? -/
theorem blk_c1b (s : MachineData) (k : Nat) (hk : k < 2 ^ 31) (hr : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) :
    At 824 s (Post (if k ≤ 1 then 572 else 827) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr, setWidth_ofNat k (by omega)]
          rw [le32' _ _ _ _ rfl (show (1#32).toInt = 1 from rfl), toInt_ofNat32 _ hk, dle1]
          by_cases h : k ≤ 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 835-836: `dc <= 1`? -/
theorem blk_c1c (s : MachineData) (k : Nat) (hk : k < 2 ^ 31) (hr : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) :
    At 834 s (Post (if k ≤ 1 then 843 else 837) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr, setWidth_ofNat k (by omega)]
          rw [le32' _ _ _ _ rfl (show (1#32).toInt = 1 from rfl), toInt_ofNat32 _ hk, dle1]
          by_cases h : k ≤ 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 844-845: `ba <= 1`? -/
theorem blk_c1d (s : MachineData) (k : Nat) (hk : k < 2 ^ 31) (hr : s.regs.rbp.toBitVec = BitVec.ofNat 64 k) :
    At 843 s (Post (if k ≤ 1 then 572 else 846) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr, setWidth_ofNat k (by omega)]
          rw [le32' _ _ _ _ rfl (show (1#32).toInt = 1 from rfl), toInt_ofNat32 _ hk, dle1]
          by_cases h : k ≤ 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 821-823: push `(x0, ba)`. -/
theorem blk_pa1 (s : MachineData) (A : BitVec 64) (t x0 ba : Nat) (ht : t + 1 < 2 ^ 31) (hx : x0 < 2 ^ 31)
    (hba : ba < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 t)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 x0) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 ba)
    (hm1 : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4 (BitVec.ofNat 32 x0).toInt)
      (A + BitVec.ofNat 64 (164 + 8 * t)) 4).isSome) :
    At 821 s (Post 824 { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 (t + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4 (BitVec.ofNat 32 x0).toInt)
        (A + BitVec.ofNat 64 (164 + 8 * t)) 4 (BitVec.ofNat 32 ba).toInt) s.df) := by
  unfold At
  have e1 : A + BitVec.ofNat 64 (8 * t) + BitVec.ofInt 64 (Int64.toInt 160) = A + BitVec.ofNat 64 (160 + 8 * t) := by
    kaddr
  have e2 : A + BitVec.ofNat 64 (8 * t) + BitVec.ofInt 64 (Int64.toInt 164) = A + BitVec.ofNat 64 (164 + 8 * t) := by
    kaddr
  sym =>
    kstep 1
    case mapped => tactic => knorm [hA, hr13]; rw [e1]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hA, hr13, hr14, setWidth_ofNat x0 (by omega)]; rw [e1, e2]; exact hm2
    kstep 1
    tactic =>
      knorm [hA, hr13, hr14, hrbp, e1, e2, setWidth_ofNat x0 (by omega), setWidth_ofNat ba (by omega),
        setWidth_ofNat t (by omega), succ32, setWidth_ofNat' (t + 1) (by omega)]
      kfin

/-- Instructions 846-849: push `(x0, ba)`, back to the pop. -/
theorem blk_pa2 (s : MachineData) (A : BitVec 64) (t x0 ba : Nat) (ht : t + 1 < 2 ^ 31) (hx : x0 < 2 ^ 31)
    (hba : ba < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 t)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 x0) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 ba)
    (hm1 : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4 (BitVec.ofNat 32 x0).toInt)
      (A + BitVec.ofNat 64 (164 + 8 * t)) 4).isSome) :
    At 846 s (Post 572 { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 (t + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4 (BitVec.ofNat 32 x0).toInt)
        (A + BitVec.ofNat 64 (164 + 8 * t)) 4 (BitVec.ofNat 32 ba).toInt) s.df) := by
  unfold At
  have e1 : A + BitVec.ofNat 64 (8 * t) + BitVec.ofInt 64 (Int64.toInt 160) = A + BitVec.ofNat 64 (160 + 8 * t) := by
    kaddr
  have e2 : A + BitVec.ofNat 64 (8 * t) + BitVec.ofInt 64 (Int64.toInt 164) = A + BitVec.ofNat 64 (164 + 8 * t) := by
    kaddr
  sym =>
    kstep 1
    case mapped => tactic => knorm [hA, hr13]; rw [e1]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hA, hr13, hr14, setWidth_ofNat x0 (by omega)]; rw [e1, e2]; exact hm2
    kstep 2
    tactic =>
      knorm [hA, hr13, hr14, hrbp, e1, e2, setWidth_ofNat x0 (by omega), setWidth_ofNat ba (by omega),
        setWidth_ofNat t (by omega), succ32, setWidth_ofNat' (t + 1) (by omega)]
      kfin

/-- Instructions 827-833: push `(x0 + nn - dc, dc)`, back to the pop. -/
theorem blk_pb1 (s : MachineData) (A : BitVec 64) (t x0 nn dc : Nat) (ht : t + 1 < 2 ^ 31) (hdc : dc ≤ nn)
    (hs : x0 + nn < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 t)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 x0) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 dc)
    (hm1 : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4
      (BitVec.ofNat 32 (x0 + (nn - dc))).toInt) (A + BitVec.ofNat 64 (164 + 8 * t)) 4).isSome) :
    At 827 s (Post 572
      { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 (t + 1)), rax := .ofBitVec (BitVec.ofNat 64 (x0 + (nn - dc))) }
      s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4 (BitVec.ofNat 32 (x0 + (nn - dc))).toInt)
        (A + BitVec.ofNat 64 (164 + 8 * t)) 4 (BitVec.ofNat 32 dc).toInt) s.df) := by
  unfold At
  have e1 : A + BitVec.ofNat 64 (8 * t) + BitVec.ofInt 64 (Int64.toInt 160) = A + BitVec.ofNat 64 (160 + 8 * t) := by
    kaddr
  have e2 : A + BitVec.ofNat 64 (8 * t) + BitVec.ofInt 64 (Int64.toInt 164) = A + BitVec.ofNat 64 (164 + 8 * t) := by
    kaddr
  have ev : BitVec.ofNat 32 x0 + (BitVec.ofNat 32 nn - BitVec.ofNat 32 dc) = BitVec.ofNat 32 (x0 + (nn - dc)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  sym =>
    kstep 3
    kstep 1
    case mapped => tactic =>
      knorm [hA, hr13, hr12, hrcx, hr14, setWidth_ofNat nn (by omega), setWidth_ofNat dc (by omega),
        setWidth_ofNat x0 (by omega), ev]
      rw [e1]; exact hm1
    kstep 1
    case mapped => tactic =>
      knorm [hA, hr13, hr12, hrcx, hr14, setWidth_ofNat nn (by omega), setWidth_ofNat dc (by omega),
        setWidth_ofNat x0 (by omega), ev, sw32_64']
      rw [e1, e2]; exact hm2
    kstep 2
    tactic =>
      knorm [hA, hr13, hr12, hrcx, hr14, e1, e2, setWidth_ofNat nn (by omega), setWidth_ofNat dc (by omega),
        setWidth_ofNat x0 (by omega), ev, sw32_64', setWidth_ofNat t (by omega), succ32,
        setWidth_ofNat' (t + 1) (by omega), setWidth_ofNat' (x0 + (nn - dc)) (by omega),
        setWidth_ofNat (x0 + (nn - dc)) (by omega)]
      kfin

/-- Instructions 837-842: push `(x0 + nn - dc, dc)`. -/
theorem blk_pb2 (s : MachineData) (A : BitVec 64) (t x0 nn dc : Nat) (ht : t + 1 < 2 ^ 31) (hdc : dc ≤ nn)
    (hs : x0 + nn < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 t)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 x0) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 dc)
    (hm1 : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4
      (BitVec.ofNat 32 (x0 + (nn - dc))).toInt) (A + BitVec.ofNat 64 (164 + 8 * t)) 4).isSome) :
    At 837 s (Post 843
      { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 (t + 1)), rax := .ofBitVec (BitVec.ofNat 64 (x0 + (nn - dc))) }
      s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4 (BitVec.ofNat 32 (x0 + (nn - dc))).toInt)
        (A + BitVec.ofNat 64 (164 + 8 * t)) 4 (BitVec.ofNat 32 dc).toInt) s.df) := by
  unfold At
  have e1 : A + BitVec.ofNat 64 (8 * t) + BitVec.ofInt 64 (Int64.toInt 160) = A + BitVec.ofNat 64 (160 + 8 * t) := by
    kaddr
  have e2 : A + BitVec.ofNat 64 (8 * t) + BitVec.ofInt 64 (Int64.toInt 164) = A + BitVec.ofNat 64 (164 + 8 * t) := by
    kaddr
  have ev : BitVec.ofNat 32 x0 + (BitVec.ofNat 32 nn - BitVec.ofNat 32 dc) = BitVec.ofNat 32 (x0 + (nn - dc)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  sym =>
    kstep 3
    kstep 1
    case mapped => tactic =>
      knorm [hA, hr13, hr12, hrcx, hr14, setWidth_ofNat nn (by omega), setWidth_ofNat dc (by omega),
        setWidth_ofNat x0 (by omega), ev]
      rw [e1]; exact hm1
    kstep 1
    case mapped => tactic =>
      knorm [hA, hr13, hr12, hrcx, hr14, setWidth_ofNat nn (by omega), setWidth_ofNat dc (by omega),
        setWidth_ofNat x0 (by omega), ev, sw32_64']
      rw [e1, e2]; exact hm2
    kstep 1
    tactic =>
      knorm [hA, hr13, hr12, hrcx, hr14, e1, e2, setWidth_ofNat nn (by omega), setWidth_ofNat dc (by omega),
        setWidth_ofNat x0 (by omega), ev, sw32_64', setWidth_ofNat t (by omega), succ32,
        setWidth_ofNat' (t + 1) (by omega), setWidth_ofNat' (x0 + (nn - dc)) (by omega),
        setWidth_ofNat (x0 + (nn - dc)) (by omega)]
      kfin

/-- Instructions 800-804: `p = x0 + xb`; `q = x0 + nn - s2`; `i = 0`. -/
theorem blk_pm (s : MachineData) (R9 : BitVec 64) (b nn s2 : Nat) (hb : b < 2 ^ 31) (hs2 : s2 ≤ nn)
    (hnn : nn < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 b)
    (hz7 : s.zmms.zmm7 = vx (BitVec.ofNat 64 nn)) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 s2) :
    At 799 s (Post 805
      { s.regs with rsi := .ofBitVec (R9 + BitVec.ofNat 64 (4 * b)),
                    r10 := .ofBitVec (R9 + BitVec.ofNat 64 (4 * (nn - s2))), rax := .ofBitVec (BitVec.ofNat 64 0) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hr9, hrbx, hz7, hrdx, vx_low, BitVec.xor_self, setWidth_ofNat nn (by omega),
        setWidth_ofNat s2 (by omega), sub32 nn s2 hs2 (by omega), setWidth_ofNat' (nn - s2) (by omega)]
      kfin

/-- Instructions 815-818: `nn`, `x0` back from `xmm7`, `xmm6`; `ba <= dc`? -/
theorem blk_pr (s : MachineData) (X12 X14 : BitVec 64) (ba dc : Nat) (hba : ba < 2 ^ 31) (hdc : dc < 2 ^ 31)
    (hz7 : s.zmms.zmm7 = vx X12) (hz6 : s.zmms.zmm6 = vx X14)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 ba) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 dc) :
    At 814 s (Post (if ba ≤ dc then 834 else 819)
      { s.regs with r12 := .ofBitVec X12, r14 := .ofBitVec X14 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hz7, hz6, vx_low, hrbp, hrcx, setWidth_ofNat ba (by omega), setWidth_ofNat dc (by omega)]
          rw [le32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hba, toInt_ofNat32 _ hdc, dle_nat]
          by_cases h : ba ≤ dc
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

end NautyVerified.Hybrid.SgAsm
