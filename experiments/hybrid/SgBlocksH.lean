import SgBlocksG

/-!
# Blocks of `refine_sg_pure`: the nontrivial division of one hit cell (`.Lnd` to `.Lsplit2`)

Instructions 400-553: the loop over `hcl`, `sameRun`, `divScan`, the `cst` updates, the
`ptn` store and `pushSmaller`. The extra fragments (from instruction 554) are elsewhere.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

variable [Kraken.WellFormedLayout sg]

/-- Instructions 401-402: the end of `hcl` in `xmm10`. -/
theorem blk_nd0 (s : MachineData) (HCL : BitVec 64) (hc : Nat)
    (hr12 : s.regs.r12.toBitVec = HCL) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 hc) :
    At 400 s (Post 403 { s.regs with rax := .ofBitVec (HCL + BitVec.ofNat 64 (4 * hc)) }
      { s.zmms with zmm10 := vx (HCL + BitVec.ofNat 64 (4 * hc)) } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr12, hrbp, ofInt_toNat, mul4]
      kfin

/-- Instructions 404-406: the end of `hcl`? -/
theorem blk_nd (s : MachineData) (PTR END : BitVec 64) (hz10 : s.zmms.zmm10 = vx END)
    (hr12 : s.regs.r12.toBitVec = PTR) :
    At 403 s (Post (if PTR = END then 550 else 407) { s.regs with rax := .ofBitVec END }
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

/-- Instructions 407-414: `v1 = hcl[i]`, `w1 = hits[lab[v1]]`, `MASH(longcode, v1)`, `v2 = v1 + 1`. -/
theorem blk_ndcell (s : MachineData) (PTR LAB HITS : BitVec 64) (v x L : Nat) (w : BitVec 32)
    (hv : v + 1 < 2 ^ 31) (hx : x < 2 ^ 31) (hL : L < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = PTR) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L)
    (hr8 : s.regs.r8.toBitVec = LAB) (hr11 : s.regs.r11.toBitVec = HITS)
    (hl : Mem.loadInt s.dmem PTR 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hlx : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * x)) 4 = some (w.toNat : Int)) :
    At 407 s (Post 415
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 v), r12 := .ofBitVec (PTR + 4#64),
                    rax := .ofBitVec (BitVec.ofNat 64 x), r13 := .ofBitVec (w.setWidth 64),
                    rbx := .ofBitVec (BitVec.ofNat 64 (mash L v)), rdx := .ofBitVec (BitVec.ofNat 64 (v + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr12]; exact kread hl
    kstep 1
    kstep 1
    case hread => tactic => knorm [hr8, signExtend_ofNat v (by omega), ofInt_toNat32]; exact kread hlx
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat x hx, ofInt_toNat32]; exact kread hw
    kstep 4
    tactic =>
      knorm [hr12, hrbx, signExtend_ofNat v (by omega), signExtend_ofNat x hx, setWidth_ofNat v (by omega),
        setWidth_ofNat' v (by omega), sw32_64', mash_bv32' L v hL (by omega), ofInt_toNat, lea1,
        setWidth_ofNat (v + 1) (by omega), setWidth_ofNat' (v + 1) (by omega)]
      kfin

/-- Instructions 415-416: the entry test of `.Lndrun`: `ptn[v1] <= level`? -/
theorem blk_ndrun0 (s : MachineData) (PTN : BitVec 64) (v : Nat) (l p : BitVec 32)
    (hr9 : s.regs.r9.toBitVec = PTN) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hp : Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * v)) 4 = some (p.toNat : Int)) :
    At 415 s (Post (if p.toInt ≤ l.toInt then 403 else 417) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrbp]; exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, sw32_64', ofInt_toNat]
          rw [le32' _ _ _ _ rfl rfl]
          by_cases h : p.toInt ≤ l.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 418-420: `hits[lab[v2]] == w1`? -/
theorem blk_ndrun2 (s : MachineData) (LAB HITS : BitVec 64) (v2 x : Nat) (w1 w : BitVec 32) (hv2 : v2 < 2 ^ 31)
    (hx : x < 2 ^ 31) (hr8 : s.regs.r8.toBitVec = LAB) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hr13 : s.regs.r13.toBitVec = w1.setWidth 64)
    (hlx : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v2)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * x)) 4 = some (w.toNat : Int)) :
    At 417 s (Post (if w = w1 then 421 else 425) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hlx
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat x hx, ofInt_toNat32]; exact kread hw
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr13, sw32_64', ofInt_toNat, sub_beq0, signExtend_ofNat x hx]
          by_cases h : w = w1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.not_false]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 421-423: `++v2`; on at `.Lndrun` while `ptn[v2 - 1] > level`. -/
theorem blk_ndrun3 (s : MachineData) (PTN : BitVec 64) (v2 : Nat) (l p : BitVec 32) (hv2 : v2 + 1 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = PTN) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hp : Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * v2)) 4 = some (p.toNat : Int)) :
    At 421 s (Post (if l.toInt < p.toInt then 417 else 424) { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (v2 + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic =>
      knorm [hr9, hrdx, setWidth_ofNat v2 (by omega), succ32, setWidth_ofNat' (v2 + 1) (by omega)]
      rw [addr_ntz PTN v2 (by omega)]; exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, hrdx, sw32_64', ofInt_toNat, setWidth_ofNat v2 (by omega), succ32,
            setWidth_ofNat' (v2 + 1) (by omega), rdx_ntz v2 (by omega)]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : l.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instruction 424: back to `.Lnd`. -/
theorem blk_ndrun4 (s : MachineData) : At 424 s (Post 403 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 426-430: park `longcode` and the struct pointer; `w2 = NAUTY_INFINITY`, `v3 = j = v2`. -/
theorem blk_ndscan0 (s : MachineData) (A : BitVec 64) (v2 L : Nat) (hv2 : v2 < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) :
    At 425 s (Post 431
      { s.regs with r14 := .ofBitVec (BitVec.ofNat 64 2000000002), rsi := .ofBitVec (BitVec.ofNat 64 v2),
                    rcx := .ofBitVec (BitVec.ofNat 64 v2) }
      { s.zmms with zmm8 := vx (BitVec.ofNat 64 L), zmm6 := vx A } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hA, hrbx, hrdx, setWidth_ofNat v2 (by omega), setWidth_ofNat' v2 (by omega)]
      kfin

/-- Instructions 443-446: `ptn[j++] > level`? -/
theorem blk_ndnext (s : MachineData) (PTN : BitVec 64) (j : Nat) (l p : BitVec 32) (hj : j + 1 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = PTN) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hp : Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * j)) 4 = some (p.toNat : Int)) :
    At 442 s (Post (if l.toInt < p.toInt then 431 else 480)
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (j + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic =>
      knorm [hr9, hrcx, setWidth_ofNat j (by omega), succ32, setWidth_ofNat' (j + 1) (by omega)]
      rw [addr_ntz PTN j (by omega)]
      exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr9, hrcx, hr15, sw32_64', rdx_ntz j (by omega), setWidth_ofNat j (by omega), succ32,
            setWidth_ofNat' (j + 1) (by omega), ofInt_toNat]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : l.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            sym =>
              kstep 1
              tactic => kfin

/-- Instructions 551-553: `nactive` back in `rbp`, `hcl` in `r12`, to `.Lmain`. -/
theorem blk_nddone (s : MachineData) (A HCL X : BitVec 64) (hz9 : s.zmms.zmm9 = vx X)
    (hA : s.regs.rdi.toBitVec = A) (h72 : Mem.loadInt s.dmem (A + 72#64) 8 = some (HCL.toNat : Int)) :
    At 550 s (Post 38 { s.regs with rbp := .ofBitVec X, r12 := .ofBitVec HCL } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h72
    kstep 1
    tactic =>
      knorm [hz9, vx_low, ofInt_toNat]
      kfin


/-- Instructions 432-435: `w3 = hits[lab[j]]`; `w3 == w1`? -/
theorem blk_nds1 (s : MachineData) (LAB HITS : BitVec 64) (j x : Nat) (w1 w3 : BitVec 32) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hr8 : s.regs.r8.toBitVec = LAB) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j) (hr13 : s.regs.r13.toBitVec = w1.setWidth 64)
    (hlx : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * x)) 4 = some (w3.toNat : Int)) :
    At 431 s (Post (if w3 = w1 then 454 else 436)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x), rbx := .ofBitVec (w3.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrcx]; exact kread hlx
    kstep 1
    case hread => tactic => knorm [hr11, signExtend_ofNat x hx, ofInt_toNat32]; exact kread hw
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr13, sw32_64', ofInt_toNat, sub_beq0, signExtend_ofNat x hx]
          by_cases h : w3 = w1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 436-437: `w3 == w2`? -/
theorem blk_nds2 (s : MachineData) (w2 w3 : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64) (hr14 : s.regs.r14.toBitVec = w2.setWidth 64) :
    At 436 s (Post (if w3 = w2 then 463 else 438) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, hr14, sw32_64', sub_beq0]
          by_cases h : w3 = w2
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 438-439: `w3 < w1`? -/
theorem blk_nds3 (s : MachineData) (w1 w3 : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64) (hr13 : s.regs.r13.toBitVec = w1.setWidth 64) :
    At 438 s (Post (if w3.toInt < w1.toInt then 469 else 440) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, hr13, sw32_64']
          rw [l32' _ _ _ _ rfl rfl]
          by_cases h : w3.toInt < w1.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 440-441: `w3 < w2`? -/
theorem blk_nds4 (s : MachineData) (w2 w3 : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64) (hr14 : s.regs.r14.toBitVec = w2.setWidth 64) :
    At 440 s (Post (if w3.toInt < w2.toInt then 447 else 442) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, hr14, sw32_64']
          rw [l32' _ _ _ _ rfl rfl]
          by_cases h : w3.toInt < w2.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 448-453, `w3 < w2`: `lab[j] = lab[v2]; lab[v2] = x; v3 = v2 + 1; w2 = w3`. -/
theorem blk_nd60 (s : MachineData) (LAB : BitVec 64) (j x v2 : Nat) (y w3 : BitVec 32) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hv2 : v2 + 1 < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64)
    (hy : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v2)) 4 = some (y.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y.toInt)
      (LAB + BitVec.ofNat 64 (4 * v2)) 4).isSome) :
    At 447 s (Post 442
      { s.regs with rdi := .ofBitVec (y.setWidth 64), rsi := .ofBitVec (BitVec.ofNat 64 (v2 + 1)),
                    r14 := .ofBitVec (w3.setWidth 64) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y.toInt)
        (LAB + BitVec.ofNat 64 (4 * v2)) 4 (BitVec.ofNat 32 x).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hy
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx, hrdx, ofInt_toNat, sw32_64']; exact hm2
    kstep 3
    tactic =>
      knorm [hr8, hrcx, hrdx, hrax, hrbx, ofInt_toNat, sw32_64', setWidth_ofNat x (by omega), lea1,
        setWidth_ofNat (v2 + 1) (by omega), setWidth_ofNat' (v2 + 1) (by omega)]
      kfin

/-- Instructions 455-462, `w3 = w1`: `lab[j] = lab[v3]; lab[v3] = lab[v2]; lab[v2] = x; ++v2; ++v3`. -/
theorem blk_nd57 (s : MachineData) (LAB : BitVec 64) (j x v2 v3 : Nat) (y3 y2 : BitVec 32) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hv2 : v2 + 1 < 2 ^ 31) (hv3 : v3 + 1 < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (hy3 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v3)) 4 = some (y3.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4).isSome)
    (hy2 : Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y3.toInt)
      (LAB + BitVec.ofNat 64 (4 * v2)) 4 = some (y2.toNat : Int))
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y3.toInt)
      (LAB + BitVec.ofNat 64 (4 * v3)) 4).isSome)
    (hm3 : (Mem.loadInt (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y3.toInt)
      (LAB + BitVec.ofNat 64 (4 * v3)) 4 y2.toInt) (LAB + BitVec.ofNat 64 (4 * v2)) 4).isSome) :
    At 454 s (Post 442
      { s.regs with rdi := .ofBitVec (y2.setWidth 64), rdx := .ofBitVec (BitVec.ofNat 64 (v2 + 1)),
                    rsi := .ofBitVec (BitVec.ofNat 64 (v3 + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y3.toInt)
        (LAB + BitVec.ofNat 64 (4 * v3)) 4 y2.toInt) (LAB + BitVec.ofNat 64 (4 * v2)) 4 (BitVec.ofNat 32 x).toInt)
      s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrsi]; exact kread hy3
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx]; exact hm1
    kstep 1
    case hread => tactic => knorm [hr8, hrcx, hrdx, ofInt_toNat, sw32_64']; exact kread hy2
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx, hrdx, hrsi, ofInt_toNat, sw32_64']; exact hm2
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx, hrdx, hrsi, ofInt_toNat, sw32_64']; exact hm3
    kstep 3
    tactic =>
      knorm [hr8, hrcx, hrdx, hrsi, hrax, ofInt_toNat, sw32_64', setWidth_ofNat x (by omega),
        setWidth_ofNat v2 (by omega), setWidth_ofNat v3 (by omega), succ32, setWidth_ofNat' (v2 + 1) (by omega),
        setWidth_ofNat' (v3 + 1) (by omega)]
      kfin

/-- Instructions 464-468, `w3 = w2`: `lab[j] = lab[v3]; lab[v3] = x; ++v3`. -/
theorem blk_nd58 (s : MachineData) (LAB : BitVec 64) (j x v3 : Nat) (y3 : BitVec 32) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hv3 : v3 + 1 < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (hy3 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v3)) 4 = some (y3.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y3.toInt)
      (LAB + BitVec.ofNat 64 (4 * v3)) 4).isSome) :
    At 463 s (Post 442
      { s.regs with rdi := .ofBitVec (y3.setWidth 64), rsi := .ofBitVec (BitVec.ofNat 64 (v3 + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y3.toInt)
        (LAB + BitVec.ofNat 64 (4 * v3)) 4 (BitVec.ofNat 32 x).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrsi]; exact kread hy3
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx, hrsi, ofInt_toNat, sw32_64']; exact hm2
    kstep 2
    tactic =>
      knorm [hr8, hrcx, hrsi, hrax, ofInt_toNat, sw32_64', setWidth_ofNat x (by omega),
        setWidth_ofNat v3 (by omega), succ32, setWidth_ofNat' (v3 + 1) (by omega)]
      kfin

/-- Instructions 470-479, `w3 < w1`: `lab[j] = lab[v2]; lab[v2] = lab[v1]; lab[v1] = x;
    v3 = v2 + 1; v2 = v1 + 1; w2 = w1; w1 = w3`. -/
theorem blk_nd59 (s : MachineData) (LAB : BitVec 64) (j x v1 v2 : Nat) (y2 y1 w1 w3 : BitVec 32) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hv1 : v1 + 1 < 2 ^ 31) (hv2 : v2 + 1 < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64) (hr13 : s.regs.r13.toBitVec = w1.setWidth 64)
    (hy2 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v2)) 4 = some (y2.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4).isSome)
    (hy1 : Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y2.toInt)
      (LAB + BitVec.ofNat 64 (4 * v1)) 4 = some (y1.toNat : Int))
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y2.toInt)
      (LAB + BitVec.ofNat 64 (4 * v2)) 4).isSome)
    (hm3 : (Mem.loadInt (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y2.toInt)
      (LAB + BitVec.ofNat 64 (4 * v2)) 4 y1.toInt) (LAB + BitVec.ofNat 64 (4 * v1)) 4).isSome) :
    At 469 s (Post 442
      { s.regs with rdi := .ofBitVec (y1.setWidth 64), rsi := .ofBitVec (BitVec.ofNat 64 (v2 + 1)),
                    rdx := .ofBitVec (BitVec.ofNat 64 (v1 + 1)), r14 := .ofBitVec (w1.setWidth 64),
                    r13 := .ofBitVec (w3.setWidth 64) } s.zmms
      (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y2.toInt)
        (LAB + BitVec.ofNat 64 (4 * v2)) 4 y1.toInt) (LAB + BitVec.ofNat 64 (4 * v1)) 4 (BitVec.ofNat 32 x).toInt)
      s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hy2
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx]; exact hm1
    kstep 1
    case hread => tactic => knorm [hr8, hrcx, hrbp, ofInt_toNat, sw32_64']; exact kread hy1
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx, hrdx, hrbp, ofInt_toNat, sw32_64']; exact hm2
    kstep 1
    case mapped => tactic => knorm [hr8, hrcx, hrdx, hrbp, ofInt_toNat, sw32_64']; exact hm3
    kstep 5
    tactic =>
      knorm [hr8, hrcx, hrdx, hrbp, hrax, hrbx, hr13, ofInt_toNat, sw32_64', setWidth_ofNat x (by omega), lea1,
        setWidth_ofNat (v1 + 1) (by omega), setWidth_ofNat' (v1 + 1) (by omega),
        setWidth_ofNat (v2 + 1) (by omega), setWidth_ofNat' (v2 + 1) (by omega)]
      kfin

/-- Instructions 481-490: `longcode` back; `MASH(MASH(longcode, w1), v2)`; `j == v2`? -/
theorem blk_nd62 (s : MachineData) (A : BitVec 64) (L j v2 : Nat) (W1 : Int) (hL : L < 2 ^ 31)
    (hj : j < 2 ^ 31) (hv2 : v2 < 2 ^ 31)
    (hz8 : s.zmms.zmm8 = vx (BitVec.ofNat 64 L)) (hz6 : s.zmms.zmm6 = vx A)
    (hr13 : s.regs.r13.toBitVec = (BitVec.ofInt 32 W1).setWidth 64)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j) :
    At 480 s (Post (if j = v2 then 403 else 491)
      { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (mash (mash L W1) v2)), rdi := .ofBitVec A }
      s.zmms s.dmem s.df) := by
  unfold At
  have hm := Proofs.RefineSg.mash_lt L W1
  sym =>
    kstep 9
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hz8, hz6, vx_low, hr13, hrdx, hrcx, sw32_64', mash_bv32 L W1 hL, setWidth_ofNat v2 (by omega),
            setWidth_ofNat j (by omega), mash_bv32' (mash L W1) v2 (by omega) hv2,
            beq_ofNat32_sub j v2 (by omega) (by omega)]
          by_cases h : j = v2
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- Instructions 491-493: `v2 == v1 + 1`? -/
theorem blk_ndc1 (s : MachineData) (v1 v2 : Nat) (hv1 : v1 + 1 < 2 ^ 31) (hv2 : v2 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1) :
    At 491 s (Post (if v2 = v1 + 1 then 494 else 497) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v1 + 1)) }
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
          knorm [hrdx, hrbp, lea1, setWidth_ofNat v2 (by omega), setWidth_ofNat (v1 + 1) (by omega), sw32_64',
            setWidth_ofNat' (v1 + 1) (by omega), beq_ofNat32_sub v2 (v1 + 1) (by omega) (by omega)]
          by_cases h : v2 = v1 + 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, bne_self_eq_false, Bool.not_false,
              Bool.false_eq_true]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 494-496: `cst[lab[v1]] = n`. -/
theorem blk_ndcs1 (s : MachineData) (A LAB CST : BitVec 64) (v x n : Nat) (hv : v < 2 ^ 31) (hx : x < 2 ^ 31)
    (hn : n < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = LAB)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v) (hr10 : s.regs.r10.toBitVec = CST)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4).isSome) :
    At 494 s (Post 497 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x), r14 := .ofBitVec (BitVec.ofNat 64 n) }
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

/-- Instructions 498-500: `v3 == v2 + 1`? -/
theorem blk_ndc2 (s : MachineData) (v2 v3 : Nat) (hv2 : v2 + 1 < 2 ^ 31) (hv3 : v3 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) :
    At 497 s (Post (if v3 = v2 + 1 then 501 else 505) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (v2 + 1)) }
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
          knorm [hrdx, hrsi, lea1, setWidth_ofNat v3 (by omega), setWidth_ofNat (v2 + 1) (by omega), sw32_64',
            setWidth_ofNat' (v2 + 1) (by omega), beq_ofNat32_sub v3 (v2 + 1) (by omega) (by omega)]
          by_cases h : v3 = v2 + 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, bne_self_eq_false, Bool.not_false,
              Bool.false_eq_true]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 501-504: `cst[lab[v2]] = n`. -/
theorem blk_ndcs2 (s : MachineData) (A LAB CST : BitVec 64) (v x n : Nat) (hv : v < 2 ^ 31) (hx : x < 2 ^ 31)
    (hn : n < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = LAB)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v) (hr10 : s.regs.r10.toBitVec = CST)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4).isSome) :
    At 501 s (Post 514 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x), r14 := .ofBitVec (BitVec.ofNat 64 n) }
      s.zmms (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4 (BitVec.ofNat 32 n).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h132
    kstep 1
    case mapped => tactic => knorm [hr10, signExtend_ofNat x hx, ofInt_toNat32]; exact hm
    kstep 1
    tactic =>
      knorm [hr10, signExtend_ofNat x hx, ofInt_toNat32, setWidth_ofNat' n (by omega), setWidth_ofNat n (by omega), sw32_64']
      kfin

/-- Instruction 506: `k = v2`. -/
theorem blk_ndsr0 (s : MachineData) (v2 : Nat) (hv2 : v2 < 2 ^ 31) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) :
    At 505 s (Post 507 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 v2) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrdx, setWidth_ofNat v2 (by omega), setWidth_ofNat' v2 (by omega)]
      kfin

/-- Instructions 508-509: `k >= v3`? -/
theorem blk_ndsr (s : MachineData) (k v3 : Nat) (hk : k < 2 ^ 31) (hv3 : v3 < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) :
    At 507 s (Post (if v3 ≤ k then 514 else 510) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hrsi, setWidth_ofNat k (by omega), setWidth_ofNat v3 (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega), dle_nat]
          by_cases h : v3 ≤ k
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 510-513: `cst[lab[k]] = v2; ++k`. -/
theorem blk_ndsr1 (s : MachineData) (LAB CST : BitVec 64) (k x v2 : Nat) (hk : k + 1 < 2 ^ 31) (hx : x < 2 ^ 31)
    (hv2 : v2 < 2 ^ 31) (hr8 : s.regs.r8.toBitVec = LAB) (hr10 : s.regs.r10.toBitVec = CST)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4).isSome) :
    At 510 s (Post 507 { s.regs with r14 := .ofBitVec (BitVec.ofNat 64 x), rax := .ofBitVec (BitVec.ofNat 64 (k + 1)) }
      s.zmms (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * x)) 4 (BitVec.ofNat 32 v2).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrax]; exact kread hl
    kstep 1
    case mapped => tactic => knorm [hr10, signExtend_ofNat x hx, ofInt_toNat32]; exact hm
    kstep 2
    tactic =>
      knorm [hr10, hrax, hrdx, signExtend_ofNat x hx, ofInt_toNat32, setWidth_ofNat v2 (by omega),
        setWidth_ofNat k (by omega), succ32, setWidth_ofNat' (k + 1) (by omega)]
      kfin

/-- Instructions 519-524: `v3 - v2 < v2 - v1`? -/
theorem blk_nd470 (s : MachineData) (v1 v2 v3 : Nat) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (hv3 : v3 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 v1)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) :
    At 519 s (Post (if v3 - v2 < v2 - v1 then 535 else 525)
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
          rw [g32' _ _ _ _ rfl rfl, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega), dlt_nat]
          by_cases h : v3 - v2 < v2 - v1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 525-527: `rax = bit(v1)`. -/
theorem blk_nd476 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c) :
    At 525 s (Post 528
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

/-- Instructions 536-538: `rax = bit(v2)`. -/
theorem blk_nd486 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c) :
    At 535 s (Post 539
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

/-- Instructions 528-531: is `v1` in `active`? -/
theorem blk_ndtest (s : MachineData) (A ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = bit c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 528 s (Post (if (w &&& bit c) = 0#64 then 532 else 535)
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c / 64)), r14 := .ofBitVec ACV } s.zmms s.dmem s.df) := by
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

/-- Instructions 532-534: `ADDELEMENT(active, v1)`; `x = v1`. -/
theorem blk_nd483 (s : MachineData) (ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hr14 : s.regs.r14.toBitVec = ACV) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (c / 64))
    (hrax : s.regs.rax.toBitVec = bit c) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c)
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 532 s (Post 543 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 c) } s.zmms
      (Mem.storeInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 (w ||| bit c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrcx, hr14, mul8]; exact kread hw
    kstep 0
    tactic => knorm [hrcx, hr14, mul8]; rw [hw]; rfl
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 2
        tactic =>
          subst hS
          knorm [hrcx, hr14, hrax, hrbp, mul8, ofInt_toNat, setWidth_ofNat c (by omega),
            setWidth_ofNat' c (by omega), BitVec.or_comm (bit c)]
          kfin

/-- Instructions 539-542: `ADDELEMENT(active, v2)`; `x = v2`. -/
theorem blk_ndor2 (s : MachineData) (A ACV w : BitVec 64) (c : Nat) (hc : c < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = bit c) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (ACV.toNat : Int))
    (hw : Mem.loadInt s.dmem (ACV + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (w.toNat : Int)) :
    At 539 s (Post 543
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c / 64)), rax := .ofBitVec (BitVec.ofNat 64 c),
                    r14 := .ofBitVec ACV } s.zmms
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
            kstep 1
            tactic =>
              subst hS
              knorm [hrdi, hrax, hrdx, mul8, ofInt_toNat, setWidth_ofNat c (by omega),
                setWidth_ofNat' c (by omega), BitVec.or_comm (bit c)]
              kfin

/-- Instructions 544-549: `act[nactive++] = x`, back to `.Lnd`. -/
theorem blk_ndpush (s : MachineData) (A ACT : BitVec 64) (na x : Nat) (hna : na + 1 < 2 ^ 31) (hx : x < 2 ^ 31)
    (hz9 : s.zmms.zmm9 = vx (BitVec.ofNat 64 na)) (hA : s.regs.rdi.toBitVec = A)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (ACT.toNat : Int))
    (hm : (Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (4 * na)) 4).isSome) :
    At 543 s (Post 403
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (na + 1)), r14 := .ofBitVec ACT }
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


/-- Instructions 515-518: `++numcells`; `ptn[v2-1] = level`; `j == v3`? -/
theorem blk_nd465 (s : MachineData) (A PTN : BitVec 64) (c l : BitVec 32) (v2 j v3 : Nat) (h1 : 1 ≤ v2)
    (hv2 : v2 < 2 ^ 31) (hj : j < 2 ^ 31) (hv3 : v3 < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr9 : s.regs.r9.toBitVec = PTN) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hc : Mem.loadInt s.dmem (A + 148#64) 4 = some (c.toNat : Int))
    (hm : (Mem.loadInt (Mem.storeInt s.dmem (A + 148#64) 4 (c + 1#32).toInt)
      (PTN + BitVec.ofNat 64 (4 * (v2 - 1))) 4).isSome) :
    At 514 s (Post (if j = v3 then 519 else 554) s.regs s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (A + 148#64) 4 (c + 1#32).toInt)
        (PTN + BitVec.ofNat 64 (4 * (v2 - 1))) 4 l.toInt) s.df) := by
  unfold At
  have ea := addr_m4' PTN v2 h1 hv2
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread hc
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        case mapped => tactic => knorm [hA, hr9, hrdx, ofInt_toNat]; rw [ea]; exact hm
        kstep 1
        tactic =>
          refine hide_flags fun S2 hS2 => ?_
          sym =>
            kstep 1
            tactic =>
              subst hS2
              knorm [hA, hr9, hrdx, hrcx, hrsi, hr15, ea, ofInt_toNat, sw32_64', setWidth_ofNat j (by omega),
                setWidth_ofNat v3 (by omega), beq_ofNat32_sub j v3 (by omega) (by omega)]
              by_cases h : j = v3
              · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true, Bool.false_eq_true]
                exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
              · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.not_false]
                exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.SgAsm
