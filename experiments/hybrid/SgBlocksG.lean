import SgBlocksF

/-!
# Blocks of `refine_sg_pure`: the `MASH` of `hitcells` and the trivial division
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem lea1 (x : Nat) : BitVec.ofNat 64 x + BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 (x + 1) := by
  rw [i64_one, show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.ofNat_add]

theorem mul8 (X : BitVec 64) (k : Nat) : X + BitVec.ofNat 64 k * 8#64 = X + BitVec.ofNat 64 (8 * k) := by
  rw [show (8 * k) = k * 8 by omega, BitVec.ofNat_mul]

variable [Kraken.WellFormedLayout sg]

/-- Instructions 290-295: `longcode = MASH(longcode, hitcells)`; is the splitter trivial? -/
theorem blk_sorted (s : MachineData) (L hc : Nat) (b : Bool) (hL : L < 2 ^ 31) (hc' : hc < 2 ^ 31)
    (hz8 : s.zmms.zmm8 = vx (BitVec.ofNat 64 L)) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 hc)
    (hr14 : s.regs.r14.toBitVec = flag b) :
    At 289 s (Post (if b then 296 else 400) { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (mash L hc)) }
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
          knorm [hz8, vx_low, hrbp, hr14, BitVec.and_self, setWidth_ofNat hc (by omega), sw32_64',
            mash_bv32' L hc hL hc']
          cases b
          · simp only [flag, Bool.false_eq_true, ↓reduceIte]
            try simp
            kfin
          · simp only [flag, ↓reduceIte]
            try simp
            kfin

/-- Instructions 296-299: the end of `hcl` in `xmm10`; `vm2` in `r13`, `mv2` in `r14d`. -/
theorem blk_tdinit (s : MachineData) (A HCL VM2 : BitVec 64) (hc : Nat) (m2 : BitVec 32)
    (hA : s.regs.rdi.toBitVec = A) (hr12 : s.regs.r12.toBitVec = HCL) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 hc)
    (h88 : Mem.loadInt s.dmem (A + 88#64) 8 = some (VM2.toNat : Int))
    (h156 : Mem.loadInt s.dmem (A + 156#64) 4 = some (m2.toNat : Int)) :
    At 296 s (Post 300
      { s.regs with rax := .ofBitVec (HCL + BitVec.ofNat 64 (4 * hc)), r13 := .ofBitVec VM2,
                    r14 := .ofBitVec (m2.setWidth 64) }
      { s.zmms with zmm10 := vx (HCL + BitVec.ofNat 64 (4 * hc)) } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h88
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h156
    kstep 0
    tactic =>
      knorm [hA, hr12, hrbp, ofInt_toNat, mul4]
      kfin

/-- Instructions 301-303: the end of `hcl`? -/
theorem blk_td (s : MachineData) (PTR END : BitVec 64) (hz10 : s.zmms.zmm10 = vx END)
    (hr12 : s.regs.r12.toBitVec = PTR) :
    At 300 s (Post (if PTR = END then 396 else 304) { s.regs with rax := .ofBitVec END }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hz10, vx_low, hr12, sub_beq0]
          by_cases h : PTR = END
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 304-311: `v1 = *hcl++`, `j = v2 = v1`, `longcode = MASH(longcode, v1)`, `k = 0`. -/
theorem blk_tdcell (s : MachineData) (PTR : BitVec 64) (v L : Nat) (hv : v < 2 ^ 31) (hL : L < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = PTR) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L)
    (hl : Mem.loadInt s.dmem PTR 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 304 s (Post 312
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 v), r12 := .ofBitVec (PTR + 4#64),
                    rcx := .ofBitVec (BitVec.ofNat 64 v), rdx := .ofBitVec (BitVec.ofNat 64 v),
                    rbx := .ofBitVec (BitVec.ofNat 64 (mash L v)), rsi := .ofBitVec 0#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr12]; exact kread hl
    kstep 7
    tactic =>
      knorm [hr12, hrbx, signExtend_ofNat v hv, setWidth_ofNat v (by omega), setWidth_ofNat' v (by omega),
        sw32_64', mash_bv32' L v hL hv, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 312-315: `lj = lab[j]`; is `vm2[lj] = mv2`? -/
theorem blk_tdl (s : MachineData) (LAB VM2 : BitVec 64) (j x : Nat) (m2 : BitVec 32) (u : BitVec 16)
    (hx : x < 2 ^ 31) (hj : j < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hr13 : s.regs.r13.toBitVec = VM2) (hr14 : s.regs.r14.toBitVec = m2.setWidth 64)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hu : Mem.loadInt s.dmem (VM2 + BitVec.ofNat 64 (2 * x)) 2 = some (u.toNat : Int)) :
    At 312 s (Post (if u = m2.setWidth 16 then 322 else 316) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrcx]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hr13, signExtend_ofNat x hx, ofInt_toNat32]; exact kread hu
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr14, ofNat16_u _ _ hr14, sub_beq0, signExtend_ofNat x hx, ofInt_toNat32]
          by_cases h : u = m2.setWidth 16
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 316-320: `lab[v2++] = lj`, `j++`; is `ptn[j - 1] > level`? -/
theorem blk_tdmiss (s : MachineData) (LAB PTN : BitVec 64) (x v2 j : Nat) (l p : BitVec 32) (hx : x < 2 ^ 31)
    (hv2 : v2 + 1 < 2 ^ 31) (hj : j + 1 < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x) (hr8 : s.regs.r8.toBitVec = LAB)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hr9 : s.regs.r9.toBitVec = PTN) (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hm : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v2)) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * v2)) 4 (BitVec.ofNat 32 x).toInt)
      (PTN + BitVec.ofNat 64 (4 * j)) 4 = some (p.toNat : Int)) :
    At 316 s (Post (if l.toInt < p.toInt then 312 else 321)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (v2 + 1)), rcx := .ofBitVec (BitVec.ofNat 64 (j + 1)) }
      s.zmms (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * v2)) 4 (BitVec.ofNat 32 x).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr8, hrdx]; exact hm
    kstep 2
    kstep 1
    case hread => tactic =>
      knorm [hr9, hr8, hrax, hrdx, hrcx, setWidth_ofNat j (by omega), succ32, setWidth_ofNat x (by omega),
        setWidth_ofNat' (j + 1) (by omega)]
      rw [addr_ntz PTN j (by omega)]
      exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr8, hr9, hrax, hrdx, hrcx, hr15, sw32_64', rdx_ntz j (by omega), rdx_ntz v2 (by omega),
            setWidth_ofNat x (by omega), setWidth_ofNat j (by omega), setWidth_ofNat v2 (by omega), succ32,
            setWidth_ofNat' (j + 1) (by omega), setWidth_ofNat' (v2 + 1) (by omega), ofInt_toNat]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : l.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instruction 321: to `.Ltdend`. -/
theorem blk_tdj (s : MachineData) : At 321 s (Post 328 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 322-327: `hits[k++] = lj`, `j++`; is `ptn[j - 1] > level`? -/
theorem blk_tdhit (s : MachineData) (HITS PTN : BitVec 64) (x k j : Nat) (l p : BitVec 32) (hx : x < 2 ^ 31)
    (hk : k + 1 < 2 ^ 31) (hj : j + 1 < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 k) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hr9 : s.regs.r9.toBitVec = PTN) (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hm : (Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * k)) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (HITS + BitVec.ofNat 64 (4 * k)) 4 (BitVec.ofNat 32 x).toInt)
      (PTN + BitVec.ofNat 64 (4 * j)) 4 = some (p.toNat : Int)) :
    At 322 s (Post (if l.toInt < p.toInt then 312 else 328)
      { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 (k + 1)), rcx := .ofBitVec (BitVec.ofNat 64 (j + 1)) }
      s.zmms (Mem.storeInt s.dmem (HITS + BitVec.ofNat 64 (4 * k)) 4 (BitVec.ofNat 32 x).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr11, hrsi]; exact hm
    kstep 2
    kstep 1
    case hread => tactic =>
      knorm [hr9, hr11, hrax, hrsi, hrcx, setWidth_ofNat j (by omega), succ32, setWidth_ofNat x (by omega),
        setWidth_ofNat' (j + 1) (by omega)]
      rw [addr_ntz PTN j (by omega)]
      exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr11, hr9, hrax, hrsi, hrcx, hr15, sw32_64', rdx_ntz j (by omega), rdx_ntz k (by omega),
            setWidth_ofNat x (by omega), setWidth_ofNat j (by omega), setWidth_ofNat k (by omega), succ32,
            setWidth_ofNat' (j + 1) (by omega), setWidth_ofNat' (k + 1) (by omega), ofInt_toNat]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : l.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 328-333: `longcode = MASH(longcode, k)`, `v3 = v2`. -/
theorem blk_tdend (s : MachineData) (L k v2 : Nat) (hL : L < 2 ^ 31) (hk : k < 2 ^ 31) (hv2 : v2 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 k)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) :
    At 328 s (Post 339
      { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (mash L k)), rcx := .ofBitVec (BitVec.ofNat 64 v2) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hrbx, hrsi, hrdx, setWidth_ofNat k (by omega), setWidth_ofNat v2 (by omega),
        setWidth_ofNat' v2 (by omega), sw32_64', mash_bv32' L k hL hk]
      kfin

/-- Instructions 339-340: `--k >= 0`, with `k ≥ 1`. -/
theorem blk_tdrt (s : MachineData) (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 k) :
    At 339 s (Post 334 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 (k - 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrsi]
          rw [setWidth_ofNat k (by omega), pred32 k hk1 (by omega), setWidth_ofNat' (k - 1) (by omega),
            msb_ofNat32 (k - 1) (by omega)]
          simp only [Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.not_false]
          exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 339-340: `--k >= 0`, with `k = 0`. -/
theorem blk_tdrt0 (s : MachineData) (hrsi : s.regs.rsi.toBitVec = 0#64) :
    At 339 s (Post 342 { s.regs with rsi := .ofBitVec ((0#32 - 1#32).setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrsi]
          simp (config := { decide := true }) only [Kraken.Effects.All, ↓reduceIte]
          exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 334-338: `j = hits[k]`, `cst[j] = v2`, `lab[v3++] = j`. -/
theorem blk_tdr (s : MachineData) (HITS CST LAB : BitVec 64) (k x v2 v3 : Nat) (hk : k < 2 ^ 31) (hx : x < 2 ^ 31)
    (hv2 : v2 < 2 ^ 31) (hv3 : v3 + 1 < 2 ^ 31)
    (hr11 : s.regs.r11.toBitVec = HITS) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 k)
    (hr10 : s.regs.r10.toBitVec = CST) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v3)
    (hl : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4 (BitVec.ofNat 32 v2).toInt)
      (LAB + BitVec.ofNat 64 (4 * v3)) 4).isSome) :
    At 334 s (Post 339
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x), rcx := .ofBitVec (BitVec.ofNat 64 (v3 + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4 (BitVec.ofNat 32 v2).toInt)
        (LAB + BitVec.ofNat 64 (4 * v3)) 4 (BitVec.ofNat 32 x).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hrsi]; exact kread hl
    kstep 1
    case mapped => tactic => knorm [hr10, signExtend_ofNat x hx, ofInt_toNat32]; exact hm1
    kstep 1
    case mapped => tactic =>
      knorm [hr10, hr8, hrcx, hrdx, signExtend_ofNat x hx, ofInt_toNat32, setWidth_ofNat v2 (by omega)]
      exact hm2
    kstep 1
    tactic =>
      knorm [hr10, hr8, hrcx, hrdx, signExtend_ofNat x hx, ofInt_toNat32, setWidth_ofNat v2 (by omega),
        setWidth_ofNat x (by omega), setWidth_ofNat v3 (by omega), succ32, setWidth_ofNat' (v3 + 1) (by omega)]
      kfin

/-- Instructions 342-343: `v3 == v2`? -/
theorem blk_tdchk1 (s : MachineData) (v2 v3 : Nat) (hv2 : v2 < 2 ^ 31) (hv3 : v3 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v3) :
    At 342 s (Post (if v3 = v2 then 300 else 344) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, hrcx, setWidth_ofNat v2 (by omega), setWidth_ofNat v3 (by omega),
            beq_ofNat32_sub v3 v2 (by omega) (by omega)]
          by_cases h : v3 = v2
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 344-345: `v1 == v2`? -/
theorem blk_tdchk2 (s : MachineData) (v1 v2 : Nat) (hv1 : v1 < 2 ^ 31) (hv2 : v2 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1) :
    At 344 s (Post (if v1 = v2 then 300 else 346) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, hrbp, setWidth_ofNat v2 (by omega), setWidth_ofNat v1 (by omega),
            beq_ofNat32_sub v1 v2 (by omega) (by omega)]
          by_cases h : v1 = v2
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 346-349: `++numcells`; `v2 == v1 + 1`? -/
theorem blk_tdsplit1 (s : MachineData) (A : BitVec 64) (c : BitVec 32) (v1 v2 : Nat) (hv1 : v1 + 1 < 2 ^ 31)
    (hv2 : v2 < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1)
    (hc : Mem.loadInt s.dmem (A + 148#64) 4 = some (c.toNat : Int)) :
    At 346 s (Post (if v2 = v1 + 1 then 350 else 353) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v1 + 1)) }
      s.zmms (Mem.storeInt s.dmem (A + 148#64) 4 (c + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread hc
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hA, hrdx, hrbp, lea1, setWidth_ofNat v2 (by omega), setWidth_ofNat (v1 + 1) (by omega), sw32_64',
            setWidth_ofNat' (v1 + 1) (by omega), beq_ofNat32_sub v2 (v1 + 1) (by omega) (by omega)]
          by_cases h : v2 = v1 + 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, bne_self_eq_false, Bool.not_false,
              Bool.false_eq_true]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 350-352: `cst[lab[v1]] = n`. -/
theorem blk_tdcs1 (s : MachineData) (A LAB CST : BitVec 64) (v x n : Nat) (hv : v < 2 ^ 31) (hx : x < 2 ^ 31)
    (hn : n < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = LAB)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v) (hr10 : s.regs.r10.toBitVec = CST)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4).isSome) :
    At 350 s (Post 353 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x), rsi := .ofBitVec (BitVec.ofNat 64 n) }
      s.zmms (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4 (BitVec.ofNat 32 n).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrbp]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h132
    kstep 1
    case mapped => tactic => knorm [hr10, signExtend_ofNat x hx, ofInt_toNat32]; exact hm
    kstep 0
    tactic =>
      knorm [hr10, signExtend_ofNat x hx, ofInt_toNat32, setWidth_ofNat' n (by omega), setWidth_ofNat n (by omega), sw32_64']
      kfin

/-- Instructions 353-356: `v3 == v2 + 1`? -/
theorem blk_tdsplit2 (s : MachineData) (v2 v3 : Nat) (hv2 : v2 + 1 < 2 ^ 31) (hv3 : v3 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v3) :
    At 353 s (Post (if v3 = v2 + 1 then 357 else 360) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v2 + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, hrcx, lea1, setWidth_ofNat v3 (by omega), setWidth_ofNat (v2 + 1) (by omega), sw32_64',
            setWidth_ofNat' (v2 + 1) (by omega), beq_ofNat32_sub v3 (v2 + 1) (by omega) (by omega)]
          by_cases h : v3 = v2 + 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, bne_self_eq_false, Bool.not_false,
              Bool.false_eq_true]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 357-359: `cst[lab[v2]] = n`. -/
theorem blk_tdcs2 (s : MachineData) (A LAB CST : BitVec 64) (v x n : Nat) (hv : v < 2 ^ 31) (hx : x < 2 ^ 31)
    (hn : n < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = LAB)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v) (hr10 : s.regs.r10.toBitVec = CST)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4).isSome) :
    At 357 s (Post 360 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x), rsi := .ofBitVec (BitVec.ofNat 64 n) }
      s.zmms (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4 (BitVec.ofNat 32 n).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h132
    kstep 1
    case mapped => tactic => knorm [hr10, signExtend_ofNat x hx, ofInt_toNat32]; exact hm
    kstep 0
    tactic =>
      knorm [hr10, signExtend_ofNat x hx, ofInt_toNat32, setWidth_ofNat' n (by omega), setWidth_ofNat n (by omega), sw32_64']
      kfin

/-- Instructions 360-370: `ptn[v2-1] = level`, `longcode = MASH(longcode, v2)`; `v2 - v1 > v3 - v2`? -/
theorem blk_tdptn (s : MachineData) (PTN : BitVec 64) (l : BitVec 32) (L v1 v2 v3 : Nat) (hL : L < 2 ^ 31)
    (h1 : 1 ≤ v2) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (hv3 : v3 < 2 ^ 31)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64) (hr9 : s.regs.r9.toBitVec = PTN)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v3)
    (hm : (Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * (v2 - 1))) 4).isSome) :
    At 360 s (Post (if v3 - v2 < v2 - v1 then 381 else 371)
      { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (mash L v2)), rax := .ofBitVec (BitVec.ofNat 64 (v2 - v1)),
                    rsi := .ofBitVec (BitVec.ofNat 64 (v3 - v2)) }
      s.zmms (Mem.storeInt s.dmem (PTN + BitVec.ofNat 64 (4 * (v2 - 1))) 4 l.toInt) s.df) := by
  unfold At
  have ea := addr_m4' PTN v2 h1 (by omega)
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr9, hrdx]; rw [ea]; exact hm
    kstep 8
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, hr9, hrdx, hrbx, hrbp, hrcx, ea, sw32_64', setWidth_ofNat v1 (by omega),
            setWidth_ofNat v2 (by omega), setWidth_ofNat v3 (by omega), mash_bv32' L v2 hL (by omega),
            sub32 v2 v1 h12 (by omega), sub32 v3 v2 h23 (by omega), setWidth_ofNat' (v2 - v1) (by omega),
            setWidth_ofNat' (v3 - v2) (by omega), setWidth_ofNat (v2 - v1) (by omega), setWidth_ofNat (v3 - v2) (by omega)]
          rw [g32' _ _ _ _ rfl rfl, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega), dlt_nat]
          by_cases h : v3 - v2 < v2 - v1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 389-395: `act[nactive++] = x` (`nactive` in `xmm9`); back to `.Ltd`. -/
theorem blk_tdpush (s : MachineData) (A ACT : BitVec 64) (na x : Nat) (hna : na + 1 < 2 ^ 31) (hx : x < 2 ^ 31)
    (hz9 : s.zmms.zmm9 = vx (BitVec.ofNat 64 na)) (hA : s.regs.rdi.toBitVec = A)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (ACT.toNat : Int))
    (hm : (Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4).isSome) :
    At 389 s (Post 300
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (na + 1)), rsi := .ofBitVec ACT }
      { s.zmms with zmm9 := vx (BitVec.ofNat 64 (na + 1)) }
      (Mem.storeInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4 (BitVec.ofNat 32 x).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    case mapped => tactic => knorm [hz9, vx_low, ofInt_toNat]; exact hm
    kstep 3
    tactic =>
      knorm [hz9, vx_low, hrax, ofInt_toNat, setWidth_ofNat x (by omega), setWidth_ofNat na (by omega), succ32,
        setWidth_ofNat' (na + 1) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show na < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show na + 1 < 2 ^ 64 by omega)]
      kfin

/-- Instructions 396-399: `nactive` back to `rbp`, `hcl` to `r12`; to `.Lmain`. -/
theorem blk_tddone (s : MachineData) (A HCL X : BitVec 64) (hz9 : s.zmms.zmm9 = vx X)
    (hA : s.regs.rdi.toBitVec = A) (h72 : Mem.loadInt s.dmem (A + 72#64) 8 = some (HCL.toNat : Int)) :
    At 396 s (Post 38 { s.regs with rbp := .ofBitVec X, r12 := .ofBitVec HCL } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h72
    kstep 1
    tactic =>
      knorm [hz9, vx_low, ofInt_toNat]
      kfin

/-- Instructions 371-374: `rsi = active`, `rax = bit(v)`. -/
theorem blk_tdbit1 (s : MachineData) (A ACV : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int)) :
    At 371 s (Post 375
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

/-- Instructions 382-385 (`v2`): `rsi = active`, `rax = bit(v)`. -/
theorem blk_tdbit2 (s : MachineData) (A ACV : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int)) :
    At 381 s (Post 386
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

/-- Instructions 375-377: is `v1` in `active`? -/
theorem blk_tdtest (s : MachineData) (ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = ACV) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = bit c)
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 375 s (Post (if (w &&& bit c) = 0#64 then 378 else 381)
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c / 64)) } s.zmms s.dmem s.df) := by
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
        case hread => tactic => knorm [hrsi, mul8]; exact kread hw
        kstep 0
        tactic =>
          refine hide_flags fun S hS => ?_
          sym =>
            kstep 1
            tactic =>
              subst hS
              knorm [hrsi, hrax, mul8, ofInt_toNat]
              by_cases h : (w &&& bit c) = 0#64
              · simp only [h, BitVec.and_comm w, beq_self_eq_true, decide_true, ↓reduceIte, Kraken.Effects.All,
                  Bool.not_true, Bool.false_eq_true]
                exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
              · have h' : (bit c &&& w) ≠ 0#64 := by rwa [BitVec.and_comm]
                simp only [show (w &&& bit c == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false,
                  h, ↓reduceIte, Kraken.Effects.All]
                exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 378-380: `ADDELEMENT(active, v1)`; `x = v1`; to the push. -/
theorem blk_tdor1 (s : MachineData) (ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = ACV) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (c / 64))
    (hrax : s.regs.rax.toBitVec = bit c) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c)
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 378 s (Post 389 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 c) } s.zmms
      (Mem.storeInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 (w ||| bit c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrcx, hrsi, mul8]; exact kread hw
    kstep 0
    tactic => knorm [hrcx, hrsi, mul8]; rw [hw]; rfl
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 2
        tactic =>
          subst hS
          knorm [hrcx, hrsi, hrax, hrbp, mul8, ofInt_toNat, setWidth_ofNat c (by omega),
            setWidth_ofNat' c (by omega), BitVec.or_comm (bit c)]
          kfin

/-- Instructions 386-388: `ADDELEMENT(active, v2)`; `x = v2`. -/
theorem blk_tdor2 (s : MachineData) (ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = ACV) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = bit c) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 386 s (Post 389
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c / 64)), rax := .ofBitVec (BitVec.ofNat 64 c) } s.zmms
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
        case hread => tactic => knorm [hrsi, mul8]; exact kread hw
        kstep 0
        tactic => knorm [hrsi, mul8]; rw [hw]; rfl
        kstep 0
        tactic =>
          refine hide_flags fun S hS => ?_
          sym =>
            kstep 1
            tactic =>
              subst hS
              knorm [hrsi, hrax, hrdx, mul8, ofInt_toNat, setWidth_ofNat c (by omega),
                setWidth_ofNat' c (by omega), BitVec.or_comm (bit c)]
              kfin

end NautyVerified.Hybrid.SgAsm
