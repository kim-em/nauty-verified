import SgBlocksK

/-!
# Blocks of `refine_sg_pure`: the extra fragments after the sort (instructions 801-916)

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

theorem sw3264 (v : Nat) (hv : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

variable [Kraken.WellFormedLayout sg]

/-- Instructions 815-817: `rax = bit(v2)`. -/
theorem blk_fb1 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c) :
    At 815 s (Post 818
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

/-- Instructions 844-846: `rdx = bit(l)`. -/
theorem blk_fb2 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 c) :
    At 844 s (Post 847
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

/-- Instructions 890-892: `rax = bit(v1)`. -/
theorem blk_fb3 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c) :
    At 890 s (Post 893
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

/-- Instructions 899-901: `rdx = bit(act[bigpos])`. -/
theorem blk_fb4 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    At 899 s (Post 902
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

/-- Instructions 906-908: `rax = bit(v1)`. -/
theorem blk_fb5 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c) :
    At 906 s (Post 909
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

/-- Instructions 818-820: `ADDELEMENT(active, v2)`. -/
theorem blk_fo1 (s : MachineData) (A ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = bit c) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 818 s (Post 821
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


/-- Instructions 802-814: `ptn`, `cst`, `level` into `r9`, `r10`, `r15`; `v1 v2 v3 j longcode` back;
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
    At 801 s (Post 815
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

/-- Instructions 822-826: `v2 - v1 < v3 - v2`? -/
theorem blk_f2 (s : MachineData) (v1 v2 v3 : Nat) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (hv3 : v3 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) :
    At 821 s (Post (if v2 - v1 < v3 - v2 then 830 else 827)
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

/-- Instructions 827-829: `bigsize = v2 - v1`, `bigpos = -1`. -/
theorem blk_f3 (s : MachineData) (b : Nat) (hb : b < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 b) :
    At 827 s (Post 836
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 b), r14 := .ofBitVec ((BitVec.ofInt 32 (-1)).setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, setWidth_ofNat b (by omega), setWidth_ofNat' b (by omega)]
      kfin

/-- Instructions 831-835: `bigsize = v3 - v2`, `bigpos = nactive - 1`, `MASH(longcode, v3 - v2)`. -/
theorem blk_f4 (s : MachineData) (b L na : Nat) (hb : b < 2 ^ 31) (hL : L < 2 ^ 31) (h1 : 1 ≤ na)
    (hna : na < 2 ^ 31) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 b)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 na) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L) :
    At 830 s (Post 836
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

/-- Instruction 837: `k = v3 - 1`. -/
theorem blk_f5 (s : MachineData) (v3 : Nat) (h1 : 1 ≤ v3) (hv3 : v3 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) :
    At 836 s (Post 838 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v3 - 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrsi, i64n1, dec64 v3 h1 (by omega), sw3264 (v3 - 1) (by omega)]
      kfin

/-- Instructions 839-840: `k >= j - 1`? -/
theorem blk_g1 (s : MachineData) (k jm1 : Nat) (hk : k < 2 ^ 31) (hj : jm1 < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 jm1) :
    At 838 s (Post (if jm1 ≤ k then 886 else 841) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 841-843: `ptn[k] = level`; `++numcells`; `l = k + 1`. -/
theorem blk_g2 (s : MachineData) (A PTN : BitVec 64) (lv c : BitVec 32) (k : Nat) (hk : k + 1 < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr9 : s.regs.r9.toBitVec = PTN) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k)
    (hr15 : s.regs.r15.toBitVec = lv.setWidth 64)
    (hm : (Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * k)) 4).isSome)
    (hc : Mem.loadInt (Mem.storeInt s.dmem (PTN + BitVec.ofNat 64 (4 * k)) 4 lv.toInt) (A + 148#64) 4 =
      some (c.toNat : Int)) :
    At 841 s (Post 844 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 (k + 1)) } s.zmms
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

end NautyVerified.Hybrid.SgAsm
