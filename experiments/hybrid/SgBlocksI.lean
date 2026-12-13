import SgBlocksH

/-!
# Blocks of `refine_sg_pure`: `sortindirect` on the extra fragments (instructions 505-800)

The `MASH` of `v3`, the registers parked in `xmm8`, `xmm11`-`xmm15`, the first push, the
pop, the insertion sort, the pivot (median of three, or of nine), the partition's scans and
swaps, the two `swapRun`s and the ordered pushes.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem i64_lit (k : Nat) (h : k < 2 ^ 63) : Int64.toInt (OfNat.ofNat k) = k := by
  rw [show (OfNat.ofNat k : Int64) = Int64.ofNat k from rfl, Int64.toInt_ofNat_of_lt (by omega)]

/-- A load at an address equal (by `bv_omega`) to the one of a known load. -/
theorem kread' {m : DataMem} {a b : BitVec 64} {n k : Nat} {x : BitVec k}
    (h : Mem.loadInt m a n = some (x.toNat : Int)) (e : b = a) :
    Mem.loadInt m b n = some ((ULift.up.{1} x).down.toNat : Int) := e ▸ h

/-- `med3` on 32-bit words, signed. -/
def m3 (a b c : BitVec 32) : BitVec 32 :=
  if a.toInt ≤ b.toInt then (if b.toInt ≤ c.toInt then b else if c.toInt ≤ a.toInt then a else c)
  else (if a.toInt ≤ c.toInt then a else if c.toInt ≤ b.toInt then b else c)

theorem m3_toInt (a b c : BitVec 32) : (m3 a b c).toInt = med3 a.toInt b.toInt c.toInt := by
  unfold m3 med3; split <;> split <;> (try split) <;> rfl

theorem reg_eta_rax (r : Reg64s) (x : BitVec 64) (h : r.rax.toBitVec = x) : r = { r with rax := .ofBitVec x } := by
  cases r; simp only at h ⊢; rw [← h]

theorem reg_eta_rsi (r : Reg64s) (x : BitVec 64) (h : r.rsi.toBitVec = x) : r = { r with rsi := .ofBitVec x } := by
  cases r; simp only at h ⊢; rw [← h]

/-- `kfin`, then a register the block left unchanged equals its stated value. -/
macro "kfin3" : tactic => `(tactic| (kfin <;> first | exact reg_eta_rax _ _ ‹_› | exact reg_eta_rsi _ _ ‹_›))

theorem i64n4 : BitVec.ofInt 64 (-4 : Int64).toInt = 0#64 - 4#64 := by decide
theorem i64n8 : BitVec.ofInt 64 (-8 : Int64).toInt = 0#64 - 8#64 := by decide
theorem i64n12 : BitVec.ofInt 64 (-12 : Int64).toInt = 0#64 - 12#64 := by decide
theorem i64p4 : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := by decide
theorem i64p8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem i64p160 : BitVec.ofInt 64 (Int64.toInt 160) = 160#64 := by decide
theorem i64p164 : BitVec.ofInt 64 (Int64.toInt 164) = 164#64 := by decide

/-- Close an address equality. -/
macro "kaddr" : tactic => `(tactic| ((try simp only [i64n4, i64n8, i64n12, i64p4, i64p8, i64p160, i64p164]) <;> bv_omega))

theorem shr1 (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 c >>> 1) = BitVec.ofNat 64 (c / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hc]
  try omega

theorem shr1' (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 ((BitVec.ofNat 32 c).ushiftRight 1) = BitVec.ofNat 64 (c / 2) := shr1 c hc

theorem dle1 (a : Nat) : decide ((a : Int) ≤ 1) = decide (a ≤ 1) := by simp only [decide_eq_decide]; omega

variable [Kraken.WellFormedLayout sg]

/-- Instructions 506-519: `MASH(longcode, v3)`; park `v1 v2 v3 j longcode` and `r12`;
    `len = j - v3`, `top = 0`; `len <= 1`? -/
theorem blk_x0 (s : MachineData) (L v3 j : Nat) (X1 X2 X12 : BitVec 64) (hL : L < 2 ^ 31) (h3j : v3 ≤ j)
    (hj : j < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j) (hrbp : s.regs.rbp.toBitVec = X1)
    (hrdx : s.regs.rdx.toBitVec = X2) (hr12 : s.regs.r12.toBitVec = X12) :
    At 505 s (Post (if j - v3 ≤ 1 then 801 else 520)
      { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (mash L v3)), rax := .ofBitVec (BitVec.ofNat 64 (j - v3)),
                    r13 := .ofBitVec 0#64 }
      { s.zmms with zmm11 := vx X1, zmm12 := vx X2, zmm13 := vx (BitVec.ofNat 64 v3),
                    zmm14 := vx (BitVec.ofNat 64 j), zmm8 := vx (BitVec.ofNat 64 (mash L v3)), zmm15 := vx X12 }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 13
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, hrsi, hrcx, hrbp, hrdx, hr12, sw32_64', BitVec.xor_self, setWidth_ofNat v3 (by omega), setWidth_ofNat j (by omega),
            mash_bv32' L v3 hL (by omega), sub32 j v3 h3j (by omega), setWidth_ofNat' (j - v3) (by omega)]
          rw [setWidth_ofNat (j - v3) (by omega), le32' _ _ _ _ rfl (show (1#32).toInt = 1 from rfl),
            toInt_ofNat32 _ (by omega), dle1]
          by_cases h : j - v3 ≤ 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 520-522: `stk[0] = v3; stk[1] = len; top = 1`. -/
theorem blk_x1 (s : MachineData) (A : BitVec 64) (v3 len : Nat) (hv3 : v3 < 2 ^ 31) (hl : len < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 len)
    (hm1 : (Mem.loadInt s.dmem (A + 160#64) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (A + 160#64) 4 (BitVec.ofNat 32 v3).toInt) (A + 164#64) 4).isSome) :
    At 520 s (Post 523 { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 1) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (A + 160#64) 4 (BitVec.ofNat 32 v3).toInt) (A + 164#64) 4
        (BitVec.ofNat 32 len).toInt) s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hA, hrsi, hrax, setWidth_ofNat v3 (by omega), setWidth_ofNat len (by omega)]
      kfin

/-- Instructions 524-525 with `top = 0`: to `L71`. -/
theorem blk_pop0 (s : MachineData) (hr13 : s.regs.r13.toBitVec = 0#64) :
    At 523 s (Post 801 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr13, BitVec.and_self]
          simp (config := { decide := true }) only [↓reduceIte, Kraken.Effects.All]
          kfin

/-- Instructions 524-531 with `top = t + 1`: pop `x0 = stk[2t]`, `nn = stk[2t+1]`; `nn >= 11`? -/
theorem blk_pop (s : MachineData) (A LAB : BitVec 64) (t x0 nn : Nat) (ht : t < 40) (hx0 : x0 < 2 ^ 31)
    (hnn : nn < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = LAB)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 (t + 1))
    (h1 : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (160 + 8 * t)) 4 = some ((BitVec.ofNat 32 x0).toNat : Int))
    (h2 : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (164 + 8 * t)) 4 = some ((BitVec.ofNat 32 nn).toNat : Int)) :
    At 523 s (Post (if nn < 11 then 532 else 550)
      { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 t), r14 := .ofBitVec (BitVec.ofNat 64 x0),
                    r12 := .ofBitVec (BitVec.ofNat 64 nn), r9 := .ofBitVec (LAB + BitVec.ofNat 64 (4 * x0)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr13, setWidth_ofNat (t + 1) (by omega), BitVec.and_self, beq_zero32 (t + 1) (by omega)]
          simp only [show (t + 1 = 0) = False from by simp, decide_false, Bool.false_eq_true, ↓reduceIte]
          sym =>
            kstep 1
            kstep 1
            case hread => tactic =>
              knorm [hA, hr13]
              refine kread' h1 ?_
              rw [i64_lit 160 (by decide)]
              bv_omega
            kstep 1
            case hread => tactic =>
              knorm [hA, hr13]
              refine kread' h2 ?_
              rw [i64_lit 164 (by decide)]
              bv_omega
            kstep 1
            tactic =>
              refine hide_flags fun S hS => ?_
              sym =>
                kstep 1
                tactic =>
                  subst hS
                  knorm [hA, hr13, hr8, setWidth_ofNat (t + 1) (by omega), pred32 (t + 1) (by omega) (by omega),
                    setWidth_ofNat' x0 (by omega), setWidth_ofNat' nn (by omega), setWidth_ofNat nn (by omega)]
                  refine hide_flags fun S2 hS2 => ?_
                  sym =>
                    kstep 1
                    tactic =>
                      subst hS2
                      knorm [Nat.add_sub_cancel, setWidth_ofNat' t (by omega)]
                      rw [ge32' _ _ _ 11 rfl rfl]
                      simp only [toInt_ofNat32 nn hnn,
                        show decide ((11 : Int) ≤ nn) = !decide (nn < 11) from by
                          by_cases h : nn < 11 <;> simp [h] <;> omega]
                      by_cases h : nn < 11
                      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                        kfin
                      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                        kfin

/-! ## The insertion sort (instructions 532-549) -/

/-- Instruction 532: `i = 1`. -/
theorem blk_is0 (s : MachineData) :
    At 532 s (Post 533 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 1) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 534-535: `i >= nn`? -/
theorem blk_isc (s : MachineData) (i nn : Nat) (hi : i < 2 ^ 31) (hnn : nn < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn) :
    At 533 s (Post (if nn ≤ i then 523 else 536) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrcx, hr12, setWidth_ofNat i (by omega), setWidth_ofNat nn (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hi, toInt_ofNat32 _ hnn, dle_nat]
          by_cases h : nn ≤ i
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 536-538: `t1 = lab[x0+i]`, `t = hits[t1]`, `j = i`. -/
theorem blk_is1 (s : MachineData) (R9 HITS : BitVec 64) (i x : Nat) (w : BitVec 32) (hi : i < 2 ^ 31)
    (hx : x < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i)
    (hl : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * x)) 4 = some (w.toNat : Int)) :
    At 536 s (Post 539
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x), rbx := .ofBitVec (w.setWidth 64),
                    rdx := .ofBitVec (BitVec.ofNat 64 i) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrcx]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat x hx, ofInt_toNat32]; exact kread hw
    kstep 1
    tactic =>
      knorm [hrcx, signExtend_ofNat x hx, setWidth_ofNat i (by omega), setWidth_ofNat' i (by omega)]
      kfin

/-- Instructions 540-542: `y = lab[x0+j-1]`; `hits[y] <= t`? -/
theorem blk_is2 (s : MachineData) (R9 HITS : BitVec 64) (j y : Nat) (t w : BitVec 32) (hj1 : 1 ≤ j)
    (hj : j < 2 ^ 31) (hy : y < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j) (hrbx : s.regs.rbx.toBitVec = t.setWidth 64)
    (hl : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (j - 1))) 4 = some ((BitVec.ofNat 32 y).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4 = some (w.toNat : Int)) :
    At 539 s (Post (if w.toInt ≤ t.toInt then 546 else 543)
      { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 y) } s.zmms s.dmem s.df) := by
  unfold At
  have ea := addr_m4' R9 j hj1 hj
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrdx]; rw [ea]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y hy, ofInt_toNat32]; exact kread hw
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, sw32_64', signExtend_ofNat y hy, ofInt_toNat32]
          rw [le32' _ _ _ _ rfl rfl]
          by_cases h : w.toInt ≤ t.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 543-545: `lab[x0+j] = y`; `--j != 0`? -/
theorem blk_is3 (s : MachineData) (R9 : BitVec 64) (j y : Nat) (hj1 : 1 ≤ j) (hj : j < 2 ^ 31) (hy : y < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = R9) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 y)
    (hm : (Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * j)) 4).isSome) :
    At 543 s (Post (if j - 1 = 0 then 546 else 539)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (j - 1)) } s.zmms
      (Mem.storeInt s.dmem (R9 + BitVec.ofNat 64 (4 * j)) 4 (BitVec.ofNat 32 y).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr9, hrdx]; exact hm
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr9, hrdx, hrsi, setWidth_ofNat j (by omega), setWidth_ofNat y (by omega),
            pred32 j hj1 (by omega), setWidth_ofNat' (j - 1) (by omega), beq_zero32 (j - 1) (by omega)]
          by_cases h : j - 1 = 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true, Bool.false_eq_true]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.not_false]
            kfin

/-- Instructions 547-549: `lab[x0+j] = t1`; `++i`. -/
theorem blk_is4 (s : MachineData) (R9 : BitVec 64) (i j x : Nat) (hi : i + 1 < 2 ^ 31) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hr9 : s.regs.r9.toBitVec = R9) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * j)) 4).isSome) :
    At 546 s (Post 533 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt s.dmem (R9 + BitVec.ofNat 64 (4 * j)) 4 (BitVec.ofNat 32 x).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr9, hrdx]; exact hm
    kstep 2
    tactic =>
      knorm [hr9, hrdx, hrax, hrcx, setWidth_ofNat x (by omega), setWidth_ofNat i (by omega), succ32,
        setWidth_ofNat' (i + 1) (by omega)]
      kfin

/-! ## The pivot (instructions 550-675) -/

/-- Instructions 561-580: `v = med3(eax, ebx, ecx)` in `esi`, to `L81`. -/
theorem blk_m3a (s : MachineData) (a b c : BitVec 32) (hrax : s.regs.rax.toBitVec = a.setWidth 64)
    (hrbx : s.regs.rbx.toBitVec = b.setWidth 64) (hrcx : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 561 s (Post 675
      { s.regs with rax := .ofBitVec ((m3 a b c).setWidth 64), rsi := .ofBitVec ((m3 a b c).setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hrbx, hrcx, sw32_64']
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h1 : b.toInt < a.toInt
          · simp only [h1, decide_true, ↓reduceIte, Kraken.Effects.All]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [hrax, hrbx, hrcx, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : a.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 2
                        tactic =>
                          knorm [hrax, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [hrax, hrbx, hrcx, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ b.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 4
                                  tactic =>
                                    knorm [hrbx, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 3
                                  tactic =>
                                    knorm [hrcx, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin
          · simp only [h1, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [hrax, hrbx, hrcx, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : b.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 4
                        tactic =>
                          knorm [hrbx, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [hrax, hrbx, hrcx, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ a.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hrax, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 4
                                  tactic =>
                                    knorm [hrcx, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin

/-- Instructions 588-604: `med3(eax, ebx, ecx)` in `eax`, to `L84`. -/
theorem blk_m3b (s : MachineData) (a b c : BitVec 32) (ha : s.regs.rax.toBitVec = a.setWidth 64)
    (hb : s.regs.rbx.toBitVec = b.setWidth 64) (hc : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 588 s (Post 605
      { s.regs with rax := .ofBitVec ((m3 a b c).setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [ha, hb, hc, sw32_64']
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h1 : b.toInt < a.toInt
          · simp only [h1, decide_true, ↓reduceIte, Kraken.Effects.All]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [ha, hb, hc, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : a.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 0
                        tactic =>
                          knorm [ha, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin3
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [ha, hb, hc, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ b.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hb, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 1
                                  tactic =>
                                    knorm [hc, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
          · simp only [h1, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [ha, hb, hc, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : b.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 2
                        tactic =>
                          knorm [hb, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin3
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [ha, hb, hc, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ a.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 0
                                  tactic =>
                                    knorm [ha, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hc, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3

/-- Instructions 615-631: `med3(eax, ebx, ecx)` in `eax`, to `L87`. -/
theorem blk_m3c (s : MachineData) (a b c : BitVec 32) (ha : s.regs.rax.toBitVec = a.setWidth 64)
    (hb : s.regs.rbx.toBitVec = b.setWidth 64) (hc : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 615 s (Post 632
      { s.regs with rax := .ofBitVec ((m3 a b c).setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [ha, hb, hc, sw32_64']
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h1 : b.toInt < a.toInt
          · simp only [h1, decide_true, ↓reduceIte, Kraken.Effects.All]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [ha, hb, hc, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : a.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 0
                        tactic =>
                          knorm [ha, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin3
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [ha, hb, hc, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ b.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hb, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 1
                                  tactic =>
                                    knorm [hc, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
          · simp only [h1, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [ha, hb, hc, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : b.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 2
                        tactic =>
                          knorm [hb, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin3
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [ha, hb, hc, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ a.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 0
                                  tactic =>
                                    knorm [ha, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hc, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3

/-- Instructions 640-656: `med3(eax, ebx, ecx)` in `eax`, to `L90`. -/
theorem blk_m3d (s : MachineData) (a b c : BitVec 32) (ha : s.regs.rax.toBitVec = a.setWidth 64)
    (hb : s.regs.rbx.toBitVec = b.setWidth 64) (hc : s.regs.rcx.toBitVec = c.setWidth 64) :
    At 640 s (Post 657
      { s.regs with rax := .ofBitVec ((m3 a b c).setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [ha, hb, hc, sw32_64']
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h1 : b.toInt < a.toInt
          · simp only [h1, decide_true, ↓reduceIte, Kraken.Effects.All]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [ha, hb, hc, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : a.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 0
                        tactic =>
                          knorm [ha, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin3
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [ha, hb, hc, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ b.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hb, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 1
                                  tactic =>
                                    knorm [hc, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
          · simp only [h1, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [ha, hb, hc, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : b.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 2
                        tactic =>
                          knorm [hb, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin3
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [ha, hb, hc, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ a.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 0
                                  tactic =>
                                    knorm [ha, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hc, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3

/-- Instructions 658-674: `v = med3(esi, ebp, eax)` in `esi`, to `L81`. -/
theorem blk_m3e (s : MachineData) (a b c : BitVec 32) (ha : s.regs.rsi.toBitVec = a.setWidth 64)
    (hb : s.regs.rbp.toBitVec = b.setWidth 64) (hc : s.regs.rax.toBitVec = c.setWidth 64) :
    At 658 s (Post 675
      { s.regs with rsi := .ofBitVec ((m3 a b c).setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [ha, hb, hc, sw32_64']
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h1 : b.toInt < a.toInt
          · simp only [h1, decide_true, ↓reduceIte, Kraken.Effects.All]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [ha, hb, hc, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : a.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 0
                        tactic =>
                          knorm [ha, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin3
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [ha, hb, hc, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ b.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hb, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 1
                                  tactic =>
                                    knorm [hc, m3, if_neg (show ¬ a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
          · simp only [h1, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            sym =>
              kstep 1
              tactic =>
                refine hide_flags fun S hS => ?_
                sym =>
                  kstep 1
                  tactic =>
                    subst hS
                    knorm [ha, hb, hc, sw32_64']
                    rw [le32' _ _ _ _ rfl rfl]
                    by_cases h2 : b.toInt ≤ c.toInt
                    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
                      sym =>
                        kstep 2
                        tactic =>
                          knorm [hb, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, ↓reduceIte, sw32_64']
                          kfin3
                    · simp only [h2, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S hS => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS
                              knorm [ha, hb, hc, sw32_64']
                              rw [le32' _ _ _ _ rfl rfl]
                              by_cases h3 : c.toInt ≤ a.toInt
                              · simp only [h3, decide_true, ↓reduceIte, Kraken.Effects.All]
                                sym =>
                                  kstep 0
                                  tactic =>
                                    knorm [ha, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3
                              · simp only [h3, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                                sym =>
                                  kstep 2
                                  tactic =>
                                    knorm [hc, m3, if_pos (show a.toInt ≤ b.toInt from by omega), h2, h3, ↓reduceIte, sw32_64']
                                    kfin3

/-- Instructions 551-552: `nn >= 320`? -/
theorem blk_pv (s : MachineData) (nn : Nat) (hnn : nn < 2 ^ 31) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn) :
    At 550 s (Post (if nn < 320 then 553 else 581) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr12, setWidth_ofNat nn (by omega)]
          rw [ge32' _ _ _ 320 rfl rfl]
          simp only [toInt_ofNat32 nn hnn,
            show decide ((320 : Int) ≤ nn) = !decide (nn < 320) from by
              by_cases h : nn < 320 <;> simp [h] <;> omega]
          by_cases h : nn < 320
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 553-560: `k(0)`, `k(nn/2)`, `k(nn-1)` in `eax`, `ebx`, `ecx`. -/
theorem blk_ld3a (s : MachineData) (R9 HITS : BitVec 64) (nn y0 y1 y2 : Nat) (w0 w1 w2 : BitVec 32)
    (h1 : 1 ≤ nn) (hnn : nn < 2 ^ 31) (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = R9) (hr11 : s.regs.r11.toBitVec = HITS)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 nn)
    (hl0 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * 0)) 4 = some ((BitVec.ofNat 32 y0).toNat : Int))
    (hw0 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y0)) 4 = some (w0.toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (nn / 2))) 4 = some ((BitVec.ofNat 32 y1).toNat : Int))
    (hw1 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y1)) 4 = some (w1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R9 + BitVec.ofNat 64 (4 * (nn - 1))) 4 = some ((BitVec.ofNat 32 y2).toNat : Int))
    (hw2 : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y2)) 4 = some (w2.toNat : Int)) :
    At 553 s (Post 561
      { s.regs with rax := .ofBitVec (w0.setWidth 64), rbx := .ofBitVec (w1.setWidth 64),
                    rcx := .ofBitVec (w2.setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9]; refine kread' hl0 ?_; kaddr
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y0 hy0, ofInt_toNat32]; exact kread hw0
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af
      try intro of
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hr9, hr12, sw32_64', setWidth_ofNat nn (by omega), shr1' nn (by omega), shr1 nn (by omega)]
          refine kread' hl1 ?_; kaddr
        kstep 1
        case hread => tactic => knorm [hr11, signExtend_ofNat y1 hy1, ofInt_toNat32]; exact kread hw1
        kstep 1
        case hread => tactic =>
          knorm [hr9, hr12]
          refine kread' hl2 ?_; kaddr
        kstep 1
        case hread => tactic => knorm [hr11, signExtend_ofNat y2 hy2, ofInt_toNat32]; exact kread hw2
        kstep 0
        tactic =>
          knorm []
          kfin

end NautyVerified.Hybrid.SgAsm
