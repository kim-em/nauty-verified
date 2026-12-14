import SgBlocksK

/-!
# Blocks of `refine_sg_pure`: the extra fragments after the sort (instructions 804-919)

The push of `v2`, the first `bigsize`/`bigpos`, the loop over the extra fragments (`frags`,
`fragRun`) and the exchange of the largest fragment with `v1` in `active`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem dec64 (v : Nat) (h : 1 ≤ v) (hv : v < 2 ^ 63) :
    BitVec.ofNat 64 v + (0#64 - 1#64) = BitVec.ofNat 64 (v - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

theorem i64p148 : BitVec.ofInt 64 (Int64.toInt 148) = 148#64 := by decide

theorem shl3 (q : Nat) (h : q < 2 ^ 60) : BitVec.ofNat 64 q <<< 3 = BitVec.ofNat 64 (8 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem dEq1 (a : Nat) (h : a < 2 ^ 32) : decide (BitVec.ofNat 32 a = 1#32) = decide (a = 1) := by
  by_cases e : a = 1
  · subst e; rfl
  · have : BitVec.ofNat 32 a ≠ 1#32 := by
      intro q; have := congrArg BitVec.toNat q; simp at this; omega
    simp [e, this]

theorem sw3264 (v : Nat) (hv : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

variable [Kraken.WellFormedLayout sg]

/-- Instructions 818-820: `rax = bit(v2)`. -/
theorem blk_fb1 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c) :
    At 818 s (Post 821
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 c), rax := .ofBitVec (bit c) } s.zmms s.dmem s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 3
    tactic =>
      knorm [hrdx, setWidth_ofNat c (by omega), cnt_eq c, setWidth_ofNat' c (by omega), cnt_eq64 c, ofInt_toNat]
      by_cases h0 : c % 64 = 0
      · simp only [h0, Nat.reduceBEq, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            knorm [← bit_eq0 c h0]
            kfin
      · simp only [show (c % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c % 64 = 1
            · simp only [show (c % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              simp only [Kraken.Effects.All]
              knorm [← bit_eq c]
              kfin
            · simp only [show (c % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              simp only [Kraken.Effects.All]
              try intro of
              knorm [← bit_eq c]
              kfin

/-- Instructions 847-849: `rdx = bit(l)`. -/
theorem blk_fb2 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 c) :
    At 847 s (Post 850
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 c), rdx := .ofBitVec (bit c) } s.zmms s.dmem s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 3
    tactic =>
      knorm [hrsi, setWidth_ofNat c (by omega), cnt_eq c, setWidth_ofNat' c (by omega), cnt_eq64 c, ofInt_toNat]
      by_cases h0 : c % 64 = 0
      · simp only [h0, Nat.reduceBEq, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            knorm [← bit_eq0 c h0]
            kfin
      · simp only [show (c % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c % 64 = 1
            · simp only [show (c % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              simp only [Kraken.Effects.All]
              knorm [← bit_eq c]
              kfin
            · simp only [show (c % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              simp only [Kraken.Effects.All]
              try intro of
              knorm [← bit_eq c]
              kfin

/-- Instructions 893-895: `rax = bit(v1)`. -/
theorem blk_fb3 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c) :
    At 893 s (Post 896
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 c), rax := .ofBitVec (bit c) } s.zmms s.dmem s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 3
    tactic =>
      knorm [hrbp, setWidth_ofNat c (by omega), cnt_eq c, setWidth_ofNat' c (by omega), cnt_eq64 c, ofInt_toNat]
      by_cases h0 : c % 64 = 0
      · simp only [h0, Nat.reduceBEq, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            knorm [← bit_eq0 c h0]
            kfin
      · simp only [show (c % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c % 64 = 1
            · simp only [show (c % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              simp only [Kraken.Effects.All]
              knorm [← bit_eq c]
              kfin
            · simp only [show (c % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              simp only [Kraken.Effects.All]
              try intro of
              knorm [← bit_eq c]
              kfin

/-- Instructions 902-904: `rdx = bit(act[bigpos])`. -/
theorem blk_fb4 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    At 902 s (Post 905
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 c), rdx := .ofBitVec (bit c) } s.zmms s.dmem s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, setWidth_ofNat c (by omega), cnt_eq c, setWidth_ofNat' c (by omega), cnt_eq64 c, ofInt_toNat]
      by_cases h0 : c % 64 = 0
      · simp only [h0, Nat.reduceBEq, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            knorm [← bit_eq0 c h0]
            kfin
      · simp only [show (c % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c % 64 = 1
            · simp only [show (c % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              simp only [Kraken.Effects.All]
              knorm [← bit_eq c]
              kfin
            · simp only [show (c % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              simp only [Kraken.Effects.All]
              try intro of
              knorm [← bit_eq c]
              kfin

/-- Instructions 909-911: `rax = bit(v1)`. -/
theorem blk_fb5 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c) :
    At 909 s (Post 912
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 c), rax := .ofBitVec (bit c) } s.zmms s.dmem s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 3
    tactic =>
      knorm [hrbp, setWidth_ofNat c (by omega), cnt_eq c, setWidth_ofNat' c (by omega), cnt_eq64 c, ofInt_toNat]
      by_cases h0 : c % 64 = 0
      · simp only [h0, Nat.reduceBEq, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            knorm [← bit_eq0 c h0]
            kfin
      · simp only [show (c % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c % 64 = 1
            · simp only [show (c % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              simp only [Kraken.Effects.All]
              knorm [← bit_eq c]
              kfin
            · simp only [show (c % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              simp only [Kraken.Effects.All]
              try intro of
              knorm [← bit_eq c]
              kfin

/-- Instructions 821-823: `ADDELEMENT(active, v2)`. -/
theorem blk_fo1 (s : MachineData) (A ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = bit c) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 821 s (Post 824
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c / 64)), r14 := .ofBitVec ACV } s.zmms
      (Mem.storeInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 (w ||| bit c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af of
      knorm [hrcx, setWidth_ofNat c (by omega), shr6' c (by omega)]
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        case hread => tactic => knorm [hrdi]; exact kread h16
        kstep 1
        case hread => tactic => knorm [hrdi, ofInt_toNat, mul8]; exact kread hw
        kstep 0
        tactic => knorm [hrdi, ofInt_toNat, mul8]; rw [hw]; rfl
        kstep 0
        tactic =>
          refine hide_flags fun S hS => ?_
          sym =>
            kstep 0
            tactic =>
              subst hS
              knorm [hrdi, hrax, hrdx, mul8, ofInt_toNat, setWidth_ofNat c (by omega),
                setWidth_ofNat' c (by omega), BitVec.or_comm (bit c)]
              kfin


/-- Instructions 805-817: `ptn`, `cst`, `level` into `r9`, `r10`, `r15`; `v1 v2 v3 j longcode` back;
    `jm1 = j - 1`; `act[nactive++] = v2`. -/
theorem blk_f0 (s : MachineData) (A PTN CST ACT X1 : BitVec 64) (lv : BitVec 32) (v2 v3 j L na : Nat)
    (hv2 : v2 < 2 ^ 31) (hj1 : 1 ≤ j) (hj : j < 2 ^ 31) (hna : na + 1 < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (PTN.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (CST.toNat : Int))
    (h128 : Mem.loadInt s.dmem (A + 128#64) 4 = some (lv.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (ACT.toNat : Int))
    (hz11 : s.zmms.zmm11 = vx X1) (hz12 : s.zmms.zmm12 = vx (BitVec.ofNat 64 v2))
    (hz13 : s.zmms.zmm13 = vx (BitVec.ofNat 64 v3)) (hz14 : s.zmms.zmm14 = vx (BitVec.ofNat 64 j))
    (hz8 : s.zmms.zmm8 = vx (BitVec.ofNat 64 L)) (hz9 : s.zmms.zmm9 = vx (BitVec.ofNat 64 na))
    (hm : (Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4).isSome) :
    At 804 s (Post 818
      { s.regs with r9 := .ofBitVec PTN, r10 := .ofBitVec CST, r15 := .ofBitVec (lv.setWidth 64),
                    rbp := .ofBitVec X1, rdx := .ofBitVec (BitVec.ofNat 64 v2), rsi := .ofBitVec (BitVec.ofNat 64 v3),
                    rcx := .ofBitVec (BitVec.ofNat 64 j), rbx := .ofBitVec (BitVec.ofNat 64 L),
                    r12 := .ofBitVec (BitVec.ofNat 64 (j - 1)), r13 := .ofBitVec (BitVec.ofNat 64 (na + 1)),
                    rax := .ofBitVec ACT } s.zmms
      (Mem.storeInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4 (BitVec.ofNat 32 v2).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h48
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h128
    kstep 7
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    case mapped => tactic => knorm [hz9, vx_low, ofInt_toNat]; exact hm
    kstep 1
    tactic =>
      knorm [hz11, hz12, hz13, hz14, hz8, hz9, vx_low, ofInt_toNat, sw32_64', setWidth_ofNat v2 (by omega),
        setWidth_ofNat na (by omega), succ32, setWidth_ofNat' (na + 1) (by omega), i64n1]
      kfin

/-- Instructions 825-829: `v2 - v1 < v3 - v2`? -/
theorem blk_f2 (s : MachineData) (v1 v2 v3 : Nat) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (hv3 : v3 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) :
    At 824 s (Post (if v2 - v1 < v3 - v2 then 833 else 830)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v2 - v1)), r14 := .ofBitVec (BitVec.ofNat 64 (v3 - v2)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, hrbp, hrsi, sw32_64', setWidth_ofNat v1 (by omega),
            setWidth_ofNat v2 (by omega), setWidth_ofNat v3 (by omega),
            sub32 v2 v1 h12 (by omega), sub32 v3 v2 h23 (by omega), setWidth_ofNat' (v2 - v1) (by omega),
            setWidth_ofNat' (v3 - v2) (by omega), setWidth_ofNat (v2 - v1) (by omega), setWidth_ofNat (v3 - v2) (by omega)]
          rw [l32' _ _ _ _ rfl rfl, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega), dlt_nat]
          by_cases h : v2 - v1 < v3 - v2
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 830-832: `bigsize = v2 - v1`, `bigpos = -1`. -/
theorem blk_f3 (s : MachineData) (b : Nat) (hb : b < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 b) :
    At 830 s (Post 839
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 b), r14 := .ofBitVec ((BitVec.ofInt 32 (-1)).setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, setWidth_ofNat b (by omega), setWidth_ofNat' b (by omega)]
      kfin

/-- Instructions 834-838: `bigsize = v3 - v2`, `bigpos = nactive - 1`, `MASH(longcode, v3 - v2)`. -/
theorem blk_f4 (s : MachineData) (b L na : Nat) (hb : b < 2 ^ 31) (hL : L < 2 ^ 31) (h1 : 1 ≤ na)
    (hna : na < 2 ^ 31) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 b)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 na) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L) :
    At 833 s (Post 839
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 b),
                    r14 := .ofBitVec (BitVec.ofNat 64 (na - 1)),
                    rbx := .ofBitVec (BitVec.ofNat 64 (mash L b)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hr14, hr13, hrbx, sw32_64', setWidth_ofNat b (by omega), setWidth_ofNat' b (by omega),
        mash_bv32' L b hL hb, i64n1, dec64 na h1 (by omega), sw3264 (na - 1) (by omega)]
      kfin

/-- Instruction 840: `k = v3 - 1`. -/
theorem blk_f5 (s : MachineData) (v3 : Nat) (h1 : 1 ≤ v3) (hv3 : v3 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) :
    At 839 s (Post 841 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v3 - 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrsi, i64n1, dec64 v3 h1 (by omega), sw3264 (v3 - 1) (by omega)]
      kfin

/-- Instructions 842-843: `k >= j - 1`? -/
theorem blk_g1 (s : MachineData) (k jm1 : Nat) (hk : k < 2 ^ 31) (hj : jm1 < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 jm1) :
    At 841 s (Post (if jm1 ≤ k then 889 else 844) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hr12, setWidth_ofNat k (by omega), setWidth_ofNat jm1 (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 k hk, toInt_ofNat32 jm1 hj, dle_nat]
          by_cases h : jm1 ≤ k
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 844-846: `ptn[k] = level`; `++numcells`; `l = k + 1`. -/
theorem blk_g2 (s : MachineData) (A PTN : BitVec 64) (lv c : BitVec 32) (k : Nat) (hk : k + 1 < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr9 : s.regs.r9.toBitVec = PTN) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k)
    (hr15 : s.regs.r15.toBitVec = lv.setWidth 64)
    (hm : (Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * k)) 4).isSome)
    (hc : Mem.loadInt (Mem.storeInt s.dmem (PTN + BitVec.ofNat 64 (4 * k)) 4 lv.toInt) (A + 148#64) 4 =
      some (c.toNat : Int)) :
    At 844 s (Post 847 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 (k + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (PTN + BitVec.ofNat 64 (4 * k)) 4 lv.toInt) (A + 148#64) 4
        (c + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr9, hrax]; exact hm
    kstep 1
    case hread => tactic => knorm [hA, hr9, hrax, hr15, sw32_64']; exact kread hc
    kstep 0
    tactic => knorm [hA, hr9, hrax, hr15, sw32_64', i64p148]; rw [hc]; rfl
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hA, hr9, hrax, hr15, sw32_64', lea1, setWidth_ofNat (k + 1) (by omega),
            setWidth_ofNat' (k + 1) (by omega)]
          kfin
/-- Instructions 912-914: `ADDELEMENT(active, v1)`. -/
theorem blk_t5 (s : MachineData) (A ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = bit c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 912 s (Post 915
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c / 64)), rdx := .ofBitVec ACV } s.zmms
      (Mem.storeInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 (w ||| bit c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af of
      knorm [hrcx, setWidth_ofNat c (by omega), shr6' c (by omega)]
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        case hread => tactic => knorm [hrdi]; exact kread h16
        kstep 1
        case hread => tactic => knorm [hrdi, ofInt_toNat, mul8]; exact kread hw
        kstep 0
        tactic => knorm [hrdi, ofInt_toNat, mul8]; rw [hw]; rfl
        kstep 0
        tactic =>
          refine hide_flags fun S hS => ?_
          sym =>
            kstep 0
            tactic =>
              subst hS
              knorm [hrdi, hrax, mul8, ofInt_toNat, setWidth_ofNat c (by omega),
                setWidth_ofNat' c (by omega), BitVec.or_comm (bit c)]
              kfin


/-- Instructions 896-899: is `v1` in `active`? -/
theorem blk_t2 (s : MachineData) (A ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = bit c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 896 s (Post (if (w &&& bit c) = 0#64 then 900 else 916)
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c / 64)), rdx := .ofBitVec ACV } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af of
      knorm [hrcx, setWidth_ofNat c (by omega), shr6' c (by omega)]
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        case hread => tactic => knorm [hrdi]; exact kread h16
        kstep 1
        case hread => tactic => knorm [hrdi, ofInt_toNat, mul8]; exact kread hw
        kstep 0
        tactic =>
          refine hide_flags fun S hS => ?_
          sym =>
            kstep 1
            tactic =>
              subst hS
              knorm [hrdi, hrax, mul8, ofInt_toNat]
              by_cases h : (w &&& bit c) = 0#64
              · simp only [h, BitVec.and_comm w, beq_self_eq_true, decide_true, ↓reduceIte, Kraken.Effects.All,
                  Bool.not_true, Bool.false_eq_true]
                exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
              · have h' : (bit c &&& w) ≠ 0#64 := by rwa [BitVec.and_comm]
                simp only [show (w &&& bit c == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false,
                  h, ↓reduceIte, Kraken.Effects.All]
                exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- Instructions 850-853: `ADDELEMENT(active, l)` through `rcx = active + 8 * (l / 64)`. -/
theorem blk_g3 (s : MachineData) (A ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrdx : s.regs.rdx.toBitVec = bit c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 850 s (Post 854
      { s.regs with rcx := .ofBitVec (ACV + BitVec.ofNat 64 (8 * (c / 64))) } s.zmms
      (Mem.storeInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 (w ||| bit c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af of
      knorm [hrcx, setWidth_ofNat c (by omega), shr6' c (by omega)]
      refine hide_flags fun S0 hS0 => ?_
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          try intro af2
          try intro of2
          knorm [shl3 (c / 64) (by omega)]
          refine hide_flags fun S1 hS1 => ?_
          sym =>
            kstep 1
            case hread => tactic => knorm [hrdi]; exact kread h16
            kstep 0
            tactic =>
              refine hide_flags fun S2 hS2 => ?_
              sym =>
                kstep 1
                case hread => tactic => knorm [ofInt_toNat, BitVec.add_comm (BitVec.ofNat 64 _)]; exact kread hw
                kstep 0
                tactic =>
                  refine hide_flags fun S3 hS3 => ?_
                  sym =>
                    kstep 0
                    tactic =>
                      subst hS3
                      knorm [hrdx, ofInt_toNat, BitVec.add_comm (BitVec.ofNat 64 _), BitVec.or_comm (bit c)]
                      kfin

/-- Instructions 854-862: `act[nactive++] = l`; `w3 = hits[lab[l]]`; `MASH(longcode, w3)`; `k = l`. -/
theorem blk_g4 (s : MachineData) (A ACT LAB HITS : BitVec 64) (l na y L : Nat) (W : Int) (hl : l < 2 ^ 31)
    (hna : na + 1 < 2 ^ 31) (hy : y < 2 ^ 31) (hL : L < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = LAB) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 l) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 na)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (ACT.toNat : Int))
    (hm : (Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4).isSome)
    (hly : Mem.loadInt (Mem.storeInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4 (BitVec.ofNat 32 l).toInt)
      (LAB + BitVec.ofNat 64 (4 * l)) 4 = some ((BitVec.ofNat 32 y).toNat : Int))
    (hw : Mem.loadInt (Mem.storeInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4 (BitVec.ofNat 32 l).toInt)
      (HITS + BitVec.ofNat 64 (4 * y)) 4 = some ((BitVec.ofInt 32 W).toNat : Int)) :
    At 854 s (Post 863
      { s.regs with rdx := .ofBitVec ((BitVec.ofInt 32 W).setWidth 64), r13 := .ofBitVec (BitVec.ofNat 64 (na + 1)),
                    rbx := .ofBitVec (BitVec.ofNat 64 (mash L W)), rax := .ofBitVec (BitVec.ofNat 64 l) } s.zmms
      (Mem.storeInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4 (BitVec.ofNat 32 l).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    case mapped => tactic => knorm [hr13]; exact hm
    kstep 2
    case hread => tactic => knorm [hr8, hrsi, hr13, hrsi, setWidth_ofNat l (by omega)]; exact kread hly
    kstep 1
    case hread => tactic =>
      knorm [hr11, hr13, hrsi, signExtend_ofNat y hy, ofInt_toNat32, setWidth_ofNat l (by omega)]
      exact kread hw
    kstep 4
    tactic =>
      knorm [hrbx, hrsi, hr13, sw32_64', mash_bv32 L W hL, setWidth_ofNat l (by omega), setWidth_ofNat na (by omega),
        succ32, setWidth_ofNat' (na + 1) (by omega), setWidth_ofNat' l (by omega)]
      kfin

/-- Instructions 864-865: `k >= j - 1`? (`fragRun`) -/
theorem blk_h1a (s : MachineData) (k jm1 : Nat) (hk : k < 2 ^ 31) (hj : jm1 < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 jm1) :
    At 863 s (Post (if jm1 ≤ k then 872 else 866) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hr12, setWidth_ofNat k (by omega), setWidth_ofNat jm1 (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 k hk, toInt_ofNat32 jm1 hj, dle_nat]
          by_cases h : jm1 ≤ k
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 866-868: `y = lab[k+1]`; `hits[y] == w3`? -/
theorem blk_h1b (s : MachineData) (LAB HITS : BitVec 64) (k y : Nat) (w w3 : BitVec 32) (hk : k + 1 < 2 ^ 31)
    (hy : y < 2 ^ 31) (hr8 : s.regs.r8.toBitVec = LAB) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k) (hrdx : s.regs.rdx.toBitVec = w3.setWidth 64)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * (k + 1))) 4 = some ((BitVec.ofNat 32 y).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4 = some (w.toNat : Int)) :
    At 866 s (Post (if w = w3 then 869 else 872) { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 y) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrax]; refine kread' hl ?_; kaddr
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat y hy, ofInt_toNat32]; exact kread hw
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, sw32_64', sub_beq0, signExtend_ofNat y hy]
          by_cases h : w = w3
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true, Bool.false_eq_true]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.not_false]
            kfin

/-- Instructions 869-871: `cst[y] = l; ++k`. -/
theorem blk_h2 (s : MachineData) (CST : BitVec 64) (k y l : Nat) (hk : k + 1 < 2 ^ 31) (hy : y < 2 ^ 31)
    (hl : l < 2 ^ 31) (hr10 : s.regs.r10.toBitVec = CST) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 y)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 l) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k)
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * y)) 4).isSome) :
    At 869 s (Post 863 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (k + 1)) } s.zmms
      (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * y)) 4 (BitVec.ofNat 32 l).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hrcx]; exact hm
    kstep 2
    tactic =>
      knorm [hr10, hrcx, hrsi, hrax, setWidth_ofNat l (by omega), setWidth_ofNat k (by omega), succ32,
        setWidth_ofNat' (k + 1) (by omega)]
      kfin

/-- Instructions 873-878: `size = k - l + 1`, `y = lab[l]`; `size != 1`? -/
theorem blk_g5 (s : MachineData) (LAB : BitVec 64) (k l y : Nat) (hlk : l ≤ k) (hk : k + 1 < 2 ^ 31)
    (hy : y < 2 ^ 31) (hr8 : s.regs.r8.toBitVec = LAB)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 l)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * l)) 4 = some ((BitVec.ofNat 32 y).toNat : Int)) :
    At 872 s (Post (if k - l + 1 = 1 then 879 else 882)
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (k - l + 1)), rdx := .ofBitVec (BitVec.ofNat 64 y) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    kstep 1
    case hread => tactic => knorm [hr8, hrsi, setWidth_ofNat l (by omega)]; exact kread hl
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hrsi, setWidth_ofNat k (by omega), setWidth_ofNat l (by omega), sub32 k l hlk (by omega),
            succ32, signExtend_ofNat y hy, sw32_64', setWidth_ofNat' (k - l) (by omega),
            succ32' (k - l) (by omega), setWidth_ofNat' (k - l + 1) (by omega), sub_beq0, dEq1 (k - l + 1) (by omega)]
          by_cases h : k - l + 1 = 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true, Bool.false_eq_true]
            kfin
          · simp only [setWidth_ofNat (k - l + 1) (by omega), dEq1 (k - l + 1) (by omega), h, decide_false,
              ↓reduceIte, Kraken.Effects.All, Bool.not_false]
            kfin

/-- Instructions 879-881: `cst[y] = n`, back to the loop. -/
theorem blk_g6 (s : MachineData) (A CST : BitVec 64) (y n : Nat) (hy : y < 2 ^ 31) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr10 : s.regs.r10.toBitVec = CST) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 y)
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * y)) 4).isSome) :
    At 879 s (Post 841 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 n) } s.zmms
      (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * y)) 4 (BitVec.ofNat 32 n).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h132
    kstep 1
    case mapped => tactic => knorm [hr10, hrdx]; exact hm
    kstep 1
    tactic =>
      knorm [hr10, hrdx, setWidth_ofNat' n (by omega), setWidth_ofNat n (by omega), sw32_64']
      kfin

/-- Instructions 883-885: `cst[y] = l`; `size <= bigsize`? -/
theorem blk_g7 (s : MachineData) (CST : BitVec 64) (y l sz bs : Nat) (hy : y < 2 ^ 31) (hl : l < 2 ^ 31)
    (hsz : sz < 2 ^ 31) (hbs : bs < 2 ^ 31) (hr10 : s.regs.r10.toBitVec = CST)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 y) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 l)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sz) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 bs)
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * y)) 4).isSome) :
    At 882 s (Post (if sz ≤ bs then 841 else 886) s.regs s.zmms
      (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * y)) 4 (BitVec.ofNat 32 l).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hrdx]; exact hm
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr10, hrdx, hrsi, hrcx, hrbp, setWidth_ofNat l (by omega), setWidth_ofNat sz (by omega),
            setWidth_ofNat bs (by omega)]
          rw [le32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hsz, toInt_ofNat32 _ hbs, dle_nat]
          by_cases h : sz ≤ bs
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 886-888: `bigsize = size`, `bigpos = nactive - 1`, back to the loop. -/
theorem blk_g8 (s : MachineData) (sz na : Nat) (hsz : sz < 2 ^ 31) (h1 : 1 ≤ na) (hna : na < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sz) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 na) :
    At 886 s (Post 841
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 sz), r14 := .ofBitVec (BitVec.ofNat 64 (na - 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrcx, hr13, sw32_64', setWidth_ofNat sz (by omega), setWidth_ofNat' sz (by omega), i64n1,
        dec64 na h1 (by omega), sw3264 (na - 1) (by omega)]
      kfin

/-- Instructions 890-892: `v1` back; `bigpos < 0`? -/
theorem blk_t1 (s : MachineData) (X1 : BitVec 64) (B : Int) (hB : -2 ^ 31 ≤ B ∧ B < 2 ^ 31)
    (hz11 : s.zmms.zmm11 = vx X1) (hr14 : s.regs.r14.toBitVec = (BitVec.ofInt 32 B).setWidth 64) :
    At 889 s (Post (if B < 0 then 916 else 893) { s.regs with rbp := .ofBitVec X1 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hz11, vx_low, hr14, sw32_64', BitVec.and_self]
          rw [show (BitVec.ofInt 32 B).msb = decide (B < 0) from by
            rw [BitVec.msb_eq_toInt, toInt_ofInt32 B hB.1 hB.2]]
          by_cases h : B < 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 900-901: `rsi = act`, `x = act[bigpos]`. -/
theorem blk_t3 (s : MachineData) (A ACT : BitVec 64) (bp x : Nat) (hbp : bp < 2 ^ 31) (hx : x < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 bp)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (ACT.toNat : Int))
    (hx' : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * bp)) 4 = some ((BitVec.ofNat 32 x).toNat : Int)) :
    At 900 s (Post 902 { s.regs with rsi := .ofBitVec ACT, rax := .ofBitVec (BitVec.ofNat 64 x) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    case hread => tactic => knorm [hA, hr14, ofInt_toNat]; exact kread hx'
    kstep 0
    tactic =>
      knorm [setWidth_ofNat' x (by omega)]
      kfin

/-- Instructions 905-908: `DELELEMENT(active, x)`. -/
theorem blk_t4 (s : MachineData) (A ACV w : BitVec 64) (x : Nat) (hx : x < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (hrdx : s.regs.rdx.toBitVec = bit x)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (x / 64))) 8 = some (w.toNat : Int)) :
    At 905 s (Post 909
      { s.regs with rdx := .ofBitVec (~~~bit x), rax := .ofBitVec (BitVec.ofNat 64 (x / 64)), rcx := .ofBitVec ACV }
      s.zmms (Mem.storeInt s.dmem (ACV + BitVec.ofNat 64 (8 * (x / 64))) 8 (w &&& ~~~bit x).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af of
      knorm [hrax, setWidth_ofNat x (by omega), shr6' x (by omega)]
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        case hread => tactic => knorm [hrdi]; exact kread h16
        kstep 1
        case hread => tactic => knorm [hrdi, ofInt_toNat, mul8]; exact kread hw
        kstep 0
        tactic => knorm [hrdi, ofInt_toNat, mul8]; rw [hw]; rfl
        kstep 0
        tactic =>
          refine hide_flags fun S hS => ?_
          sym =>
            kstep 0
            tactic =>
              subst hS
              knorm [hrdi, hrax, hrdx, mul8, ofInt_toNat, BitVec.and_comm (~~~bit x)]
              kfin

/-- Instruction 915: `act[bigpos] = v1`. -/
theorem blk_t5b (s : MachineData) (ACT : BitVec 64) (bp v1 : Nat) (hbp : bp < 2 ^ 31) (hv : v1 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = ACT) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 bp)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1)
    (hm : (Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * bp)) 4).isSome) :
    At 915 s (Post 916 s.regs s.zmms
      (Mem.storeInt s.dmem (ACT + BitVec.ofNat 64 (4 * bp)) 4 (BitVec.ofNat 32 v1).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hr14]; exact hm
    kstep 0
    tactic =>
      knorm [hrsi, hr14, hrbp, setWidth_ofNat v1 (by omega)]
      kfin

/-- Instructions 917-919: `nactive` to `xmm9`, `hcl` cursor back to `r12`, to `.Lnd`. -/
theorem blk_t6 (s : MachineData) (X15 : BitVec 64) (hz15 : s.zmms.zmm15 = vx X15) :
    At 916 s (Post 359 { s.regs with r12 := .ofBitVec X15 } { s.zmms with zmm9 := vx s.regs.r13.toBitVec }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hz15, vx_low]
      kfin

end NautyVerified.Hybrid.SgAsm
