import SgExit

/-!
# Blocks of `refine_sg_pure`: the choice of the splitter and `RESETMARKS1`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem mash_bv32' (L c : Nat) (hL : L < 2 ^ 31) (hc : c < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofNat 32 c + ((BitVec.ofNat 64 L).setWidth 32 ^^^ 27421#32) &&& 32767#32) =
      BitVec.ofNat 64 (mash L c) := by
  have := mash_bv32 L c hL
  rwa [BitVec.ofInt_natCast] at this

variable [Kraken.WellFormedLayout sg]

/-- A two-way branch: close both cases of a decided condition with the exact post. -/
macro "kbranch" h:ident : tactic => `(tactic| (
  by_cases $h:ident : _ <;> skip))

/-- Instructions 44-45: `rsi = act`, `i = 0`. -/
theorem blk_selinit (s : MachineData) (A ACT : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (ACT.toNat : Int)) :
    At 44 s (Post 46 { s.regs with rsi := .ofBitVec ACT, rcx := .ofBitVec (BitVec.ofNat 64 0) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    tactic =>
      knorm [hA, ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 47-48: no trivial cell among the first `nactive`. -/
theorem blk_sel1 (s : MachineData) (i na : Nat) (hi : i < 2 ^ 31) (hna : na < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 na) :
    At 46 s (Post (if na ≤ i then 62 else 49) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrcx, hrbp, setWidth_ofNat i (by omega), setWidth_ofNat na (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hi, toInt_ofNat32 _ hna]
          by_cases h : na ≤ i
          · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 49-50: no trivial cell among the first ten. -/
theorem blk_sel2 (s : MachineData) (i : Nat) (hi : i < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i) :
    At 49 s (Post (if 10 ≤ i then 62 else 51) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrcx, setWidth_ofNat i (by omega)]
          rw [ge32' _ (10#32) _ 10 rfl (by decide), toInt_ofNat32 _ hi]
          by_cases h : 10 ≤ i
          · simp only [h, show ((10 : Int) ≤ i) by omega, decide_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, show ¬ ((10 : Int) ≤ i) by omega, decide_false, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 51-53: `r13 = act[i]`; is `ptn[r13] <= level`? -/
theorem blk_sel3 (s : MachineData) (ACT PT : BitVec 64) (i a : Nat) (lv p : BitVec 32) (ha : a < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i) (hrsi : s.regs.rsi.toBitVec = ACT)
    (hr9 : s.regs.r9.toBitVec = PT) (hr15 : s.regs.r15.toBitVec = lv.setWidth 64)
    (hl : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 a).toNat : Int))
    (hp : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * a)) 4 = some (p.toNat : Int)) :
    At 51 s (Post (if p.toInt ≤ lv.toInt then 56 else 54)
      { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 a) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrcx, hrsi]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hr9, signExtend_ofNat a ha]; exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, sw32_64', ofInt_toNat32, signExtend_ofNat a ha]
          rw [le32' _ _ _ _ rfl rfl]
          by_cases h : p.toInt ≤ lv.toInt
          · simp only [h, decide_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 54-55: `i++`. -/
theorem blk_sel4 (s : MachineData) (i : Nat) (hi : i + 1 < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i) :
    At 54 s (Post 46 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, setWidth_ofNat i (by omega), succ32, setWidth_ofNat' (i + 1) (by omega)]
      kfin

/-- Instructions 57-61: a trivial cell at `act[i]`: `act[i] = act[--nactive]`, `trivsplit = 1`. -/
theorem blk_trivsel (s : MachineData) (ACT : BitVec 64) (i na : Nat) (q : BitVec 32) (h1 : 1 ≤ na)
    (hna : na < 2 ^ 31) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 na) (hrsi : s.regs.rsi.toBitVec = ACT)
    (hq : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * (na - 1))) 4 = some (q.toNat : Int))
    (hm : (Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 56 s (Post 68
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (na - 1)), rax := .ofBitVec (q.setWidth 64),
          r14 := .ofBitVec (1#64) }
      s.zmms (Mem.storeInt s.dmem (ACT + BitVec.ofNat 64 (4 * i)) 4 q.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic =>
      knorm [hrbp, hrsi, setWidth_ofNat na (by omega), pred32 na h1 (by omega), setWidth_ofNat' (na - 1) (by omega)]
      exact kread hq
    kstep 1
    case mapped => tactic => knorm [hrcx, hrsi]; exact hm
    kstep 2
    tactic =>
      knorm [hrbp, hrcx, hrsi, setWidth_ofNat na (by omega), pred32 na h1 (by omega),
        setWidth_ofNat' (na - 1) (by omega), sw32_64', ofInt_toNat32]
      kfin

/-- Instructions 63-67: no trivial cell among the first ten: the splitter is
    `act[--nactive]`, `trivsplit = (ptn[isplit] <= level)`. -/
theorem blk_nosel (s : MachineData) (ACT PT : BitVec 64) (na a : Nat) (lv p : BitVec 32) (h1 : 1 ≤ na)
    (hna : na < 2 ^ 31) (ha : a < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 na) (hrsi : s.regs.rsi.toBitVec = ACT)
    (hr9 : s.regs.r9.toBitVec = PT) (hr15 : s.regs.r15.toBitVec = lv.setWidth 64)
    (hl : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * (na - 1))) 4 = some ((BitVec.ofNat 32 a).toNat : Int))
    (hp : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * a)) 4 = some (p.toNat : Int)) :
    At 62 s (Post 68
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (na - 1)), r13 := .ofBitVec (BitVec.ofNat 64 a),
          r14 := .ofBitVec (if p.toInt ≤ lv.toInt then 1#64 else 0#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic =>
      knorm [hrbp, hrsi, setWidth_ofNat na (by omega), pred32 na h1 (by omega), setWidth_ofNat' (na - 1) (by omega)]
      exact kread hl
    kstep 1
    kstep 1
    case hread => tactic => knorm [hr9, signExtend_ofNat a ha]; exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbp, hr15, sw32_64', ofInt_toNat32, signExtend_ofNat a ha, setWidth_ofNat na (by omega),
            pred32 na h1 (by omega), setWidth_ofNat' (na - 1) (by omega)]
          rw [le32' _ _ _ _ rfl rfl]
          simp only [BitVec.xor_self, BitVec.setWidth_zero]
          by_cases h : p.toInt ≤ lv.toInt
          · simp only [h, decide_true, ↓reduceIte, Bool.toNat_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Bool.toNat_false]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 69-72: `rsi = active`, `rax = bit(isplit)`. -/
theorem blk_del1 (s : MachineData) (A ACV : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int)) :
    At 68 s (Post 73
      { s.regs with
          rsi := .ofBitVec ACV, rcx := .ofBitVec (BitVec.ofNat 64 c), rax := .ofBitVec (bit c) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h16
    kstep 3
    tactic =>
      knorm [hr13, setWidth_ofNat c (by omega), cnt_eq c, setWidth_ofNat' c (by omega), cnt_eq64 c, ofInt_toNat]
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

/-- Instructions 73-78: `DELELEMENT(active, isplit)` and `longcode = MASH(longcode, isplit)`. -/
theorem blk_del2 (s : MachineData) (ACV w : BitVec 64) (c L : Nat) (hc : c < 2 ^ 31) (hL : L < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = ACV) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 c) (hrax : s.regs.rax.toBitVec = bit c)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L)
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 73 s (Post 79
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (c / 64)), rax := .ofBitVec (~~~bit c),
          rbx := .ofBitVec (BitVec.ofNat 64 (mash L c)) }
      s.zmms (Mem.storeInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 (w &&& ~~~bit c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af of
      knorm [hrcx, setWidth_ofNat c (by omega), shr6' c (by omega)]
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hw
        kstep 0
        tactic => knorm [hrsi]; rw [hw]; rfl
        kstep 0
        tactic =>
          refine hide_flags fun S hS => ?_
          sym =>
            kstep 3
            tactic =>
              knorm [hrbx, hr13, hrax, hrsi, setWidth_ofNat c (by omega), sw32_64', mash_bv32' L c hL hc,
                ofInt_toNat]
              kfin
/-- Instructions 80-83: `if (mv1++ >= 32000)`. -/
theorem blk_mv1 (s : MachineData) (A : BitVec 64) (v : BitVec 32) (hA : s.regs.rdi.toBitVec = A)
    (hv : Mem.loadInt s.dmem (A + 152#64) 4 = some (v.toNat : Int))
    (hm : (Mem.loadInt s.dmem (A + 152#64) 4).isSome) :
    At 79 s (Post (if v.toInt < 32000 then 95 else 84)
      { s.regs with rax := .ofBitVec (v.setWidth 64), rdx := .ofBitVec ((v + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (A + 152#64) 4 (v + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread hv
    kstep 1
    kstep 1
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 2
        tactic =>
          knorm [hA, i64_one, sw32_64', sw_add1, show Int64.toInt 152 = 152 by decide]
          rw [l32' _ (32000#32) _ 32000 rfl (by decide)]
          by_cases h : v.toInt < 32000
          · simp only [h, decide_true, ↓reduceIte]
            simp only [Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp only [Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 85-87: clear `vm1[0..vm1sz-1]`. -/
theorem blk_clrinit1 (s : MachineData) (A VM SZ : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (hp : Mem.loadInt s.dmem (A + 80#64) 8 = some (VM.toNat : Int))
    (hz : Mem.loadInt s.dmem (A + 96#64) 8 = some (SZ.toNat : Int)) :
    At 84 s (Post 91
      { s.regs with rsi := .ofBitVec VM, rcx := .ofBitVec SZ, rax := .ofBitVec (BitVec.ofNat 64 0) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread hp
    kstep 1
    case hread => tactic => knorm [hA]; exact kread hz
    kstep 2
    tactic =>
      knorm [hA, ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 92-93: `i < vm1sz`? -/
theorem blk_clrt1 (s : MachineData) (i : Nat) (SZ : BitVec 64) (hi : i < 2 ^ 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrcx : s.regs.rcx.toBitVec = SZ) :
    At 91 s (Post (if i < SZ.toNat then 88 else 94) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hrcx, cf64]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
          by_cases h : i < SZ.toNat
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 89-90: `vm1[i] = 0`, `i++`. -/
theorem blk_clr1 (s : MachineData) (VM : BitVec 64) (i : Nat) (hi : i + 1 < 2 ^ 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrsi : s.regs.rsi.toBitVec = VM)
    (hm : (Mem.loadInt s.dmem (VM + BitVec.ofNat 64 (2 * i)) 2).isSome) :
    At 88 s (Post 91 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt s.dmem (VM + BitVec.ofNat 64 (2 * i)) 2 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrax, hrsi]; exact hm
    kstep 1
    tactic =>
      knorm [hrax, hrsi, succ64', Int.cast_ofNat_Int]
      kfin

/-- Instruction 94: `mv1 = 1`. -/
theorem blk_mvone1 (s : MachineData) (A : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (hm : (Mem.loadInt s.dmem (A + 152#64) 4).isSome) :
    At 94 s (Post 95 s.regs s.zmms (Mem.storeInt s.dmem (A + 152#64) 4 1) s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hA, show Int64.toInt 152 = 152 by decide]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 101-104: `if (mv2++ >= 32000)`. -/
theorem blk_mv2 (s : MachineData) (A : BitVec 64) (v : BitVec 32) (hA : s.regs.rdi.toBitVec = A)
    (hv : Mem.loadInt s.dmem (A + 156#64) 4 = some (v.toNat : Int))
    (hm : (Mem.loadInt s.dmem (A + 156#64) 4).isSome) :
    At 100 s (Post (if v.toInt < 32000 then 116 else 105)
      { s.regs with rax := .ofBitVec (v.setWidth 64), rdx := .ofBitVec ((v + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (A + 156#64) 4 (v + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread hv
    kstep 1
    kstep 1
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 2
        tactic =>
          knorm [hA, i64_one, sw32_64', sw_add1, show Int64.toInt 156 = 156 by decide]
          rw [l32' _ (32000#32) _ 32000 rfl (by decide)]
          by_cases h : v.toInt < 32000
          · simp only [h, decide_true, ↓reduceIte]
            simp only [Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp only [Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 106-108: clear `vm2[0..vm2sz-1]`. -/
theorem blk_clrinit2 (s : MachineData) (A VM SZ : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (hp : Mem.loadInt s.dmem (A + 88#64) 8 = some (VM.toNat : Int))
    (hz : Mem.loadInt s.dmem (A + 104#64) 8 = some (SZ.toNat : Int)) :
    At 105 s (Post 112
      { s.regs with rsi := .ofBitVec VM, rcx := .ofBitVec SZ, rax := .ofBitVec (BitVec.ofNat 64 0) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread hp
    kstep 1
    case hread => tactic => knorm [hA]; exact kread hz
    kstep 2
    tactic =>
      knorm [hA, ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 113-114: `i < vm2sz`? -/
theorem blk_clrt2 (s : MachineData) (i : Nat) (SZ : BitVec 64) (hi : i < 2 ^ 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrcx : s.regs.rcx.toBitVec = SZ) :
    At 112 s (Post (if i < SZ.toNat then 109 else 115) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hrcx, cf64]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
          by_cases h : i < SZ.toNat
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 110-111: `vm2[i] = 0`, `i++`. -/
theorem blk_clr2 (s : MachineData) (VM : BitVec 64) (i : Nat) (hi : i + 1 < 2 ^ 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrsi : s.regs.rsi.toBitVec = VM)
    (hm : (Mem.loadInt s.dmem (VM + BitVec.ofNat 64 (2 * i)) 2).isSome) :
    At 109 s (Post 112 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt s.dmem (VM + BitVec.ofNat 64 (2 * i)) 2 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrax, hrsi]; exact hm
    kstep 1
    tactic =>
      knorm [hrax, hrsi, succ64', Int.cast_ofNat_Int]
      kfin

/-- Instruction 115: `mv2 = 1`. -/
theorem blk_mvone2 (s : MachineData) (A : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (hm : (Mem.loadInt s.dmem (A + 156#64) 4).isSome) :
    At 115 s (Post 116 s.regs s.zmms (Mem.storeInt s.dmem (A + 156#64) 4 1) s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hA, show Int64.toInt 156 = 156 by decide]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.SgAsm
