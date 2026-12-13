import SgBlocksG

/-!
# Blocks of `refine_sg_pure`: the nontrivial division of one hit cell (`.Lnd` to `.Lsplit2`)

Instructions 353-504: the loop over `hcl`, `sameRun`, `divScan`, the `cst` updates, the
`ptn` store and `pushSmaller`. The extra fragments (from instruction 505) are elsewhere.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

variable [Kraken.WellFormedLayout sg]

/-- Instructions 354-355: the end of `hcl` in `xmm10`. -/
theorem blk_nd0 (s : MachineData) (HCL : BitVec 64) (hc : Nat)
    (hr12 : s.regs.r12.toBitVec = HCL) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 hc) :
    At 353 s (Post 356 { s.regs with rax := .ofBitVec (HCL + BitVec.ofNat 64 (4 * hc)) }
      { s.zmms with zmm10 := vx (HCL + BitVec.ofNat 64 (4 * hc)) } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr12, hrbp, ofInt_toNat, mul4]
      kfin

/-- Instructions 357-359: the end of `hcl`? -/
theorem blk_nd (s : MachineData) (PTR END : BitVec 64) (hz10 : s.zmms.zmm10 = vx END)
    (hr12 : s.regs.r12.toBitVec = PTR) :
    At 356 s (Post (if PTR = END then 501 else 360) { s.regs with rax := .ofBitVec END }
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

/-- Instructions 360-367: `v1 = hcl[i]`, `w1 = hits[lab[v1]]`, `MASH(longcode, v1)`, `v2 = v1 + 1`. -/
theorem blk_ndcell (s : MachineData) (PTR LAB HITS : BitVec 64) (v x L : Nat) (w : BitVec 32)
    (hv : v + 1 < 2 ^ 31) (hx : x < 2 ^ 31) (hL : L < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = PTR) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L)
    (hr8 : s.regs.r8.toBitVec = LAB) (hr11 : s.regs.r11.toBitVec = HITS)
    (hl : Mem.loadInt s.dmem PTR 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hlx : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * x)) 4 = some (w.toNat : Int)) :
    At 360 s (Post 368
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

/-- Instructions 369-370: `ptn[v2-1] <= level`? -/
theorem blk_ndrun (s : MachineData) (PTN : BitVec 64) (v2 : Nat) (l p : BitVec 32) (h1 : 1 ≤ v2) (hv2 : v2 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = PTN) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hp : Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * (v2 - 1))) 4 = some (p.toNat : Int)) :
    At 368 s (Post (if p.toInt ≤ l.toInt then 356 else 371) s.regs s.zmms s.dmem s.df) := by
  unfold At
  have ea := addr_m4' PTN v2 h1 hv2
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrdx]; rw [ea]; exact kread hp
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

/-- Instructions 371-373: `hits[lab[v2]] == w1`? -/
theorem blk_ndrun2 (s : MachineData) (LAB HITS : BitVec 64) (v2 x : Nat) (w1 w : BitVec 32) (hv2 : v2 < 2 ^ 31)
    (hx : x < 2 ^ 31) (hr8 : s.regs.r8.toBitVec = LAB) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hr13 : s.regs.r13.toBitVec = w1.setWidth 64)
    (hlx : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v2)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * x)) 4 = some (w.toNat : Int)) :
    At 371 s (Post (if w = w1 then 374 else 376) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 x) }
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

/-- Instructions 374-375: `++v2`. -/
theorem blk_ndrun3 (s : MachineData) (v2 : Nat) (hv2 : v2 + 1 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) :
    At 374 s (Post 368 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (v2 + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrdx, setWidth_ofNat v2 (by omega), succ32, setWidth_ofNat' (v2 + 1) (by omega)]
      kfin

/-- Instructions 377-381: park `longcode` and the struct pointer; `w2 = NAUTY_INFINITY`, `v3 = j = v2`. -/
theorem blk_ndscan0 (s : MachineData) (A : BitVec 64) (v2 L : Nat) (hv2 : v2 < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 L)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) :
    At 376 s (Post 382
      { s.regs with r14 := .ofBitVec (BitVec.ofNat 64 2000000002), rsi := .ofBitVec (BitVec.ofNat 64 v2),
                    rcx := .ofBitVec (BitVec.ofNat 64 v2) }
      { s.zmms with zmm8 := vx (BitVec.ofNat 64 L), zmm6 := vx A } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hA, hrbx, hrdx, setWidth_ofNat v2 (by omega), setWidth_ofNat' v2 (by omega)]
      kfin

/-- Instructions 394-397: `ptn[j++] > level`? -/
theorem blk_ndnext (s : MachineData) (PTN : BitVec 64) (j : Nat) (l p : BitVec 32) (hj : j + 1 < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = PTN) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hp : Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * j)) 4 = some (p.toNat : Int)) :
    At 393 s (Post (if l.toInt < p.toInt then 382 else 431)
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

/-- Instructions 502-504: `nactive` back in `rbp`, `hcl` in `r12`, to `.Lmain`. -/
theorem blk_nddone (s : MachineData) (A HCL X : BitVec 64) (hz9 : s.zmms.zmm9 = vx X)
    (hA : s.regs.rdi.toBitVec = A) (h72 : Mem.loadInt s.dmem (A + 72#64) 8 = some (HCL.toNat : Int)) :
    At 501 s (Post 37 { s.regs with rbp := .ofBitVec X, r12 := .ofBitVec HCL } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h72
    kstep 1
    tactic =>
      knorm [hz9, vx_low, ofInt_toNat]
      kfin


/-- Instructions 383-386: `w3 = hits[lab[j]]`; `w3 == w1`? -/
theorem blk_nds1 (s : MachineData) (LAB HITS : BitVec 64) (j x : Nat) (w1 w3 : BitVec 32) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hr8 : s.regs.r8.toBitVec = LAB) (hr11 : s.regs.r11.toBitVec = HITS)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j) (hr13 : s.regs.r13.toBitVec = w1.setWidth 64)
    (hlx : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * x)) 4 = some (w3.toNat : Int)) :
    At 382 s (Post (if w3 = w1 then 405 else 387)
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

/-- Instructions 387-388: `w3 == w2`? -/
theorem blk_nds2 (s : MachineData) (w2 w3 : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64) (hr14 : s.regs.r14.toBitVec = w2.setWidth 64) :
    At 387 s (Post (if w3 = w2 then 414 else 389) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 389-390: `w3 < w1`? -/
theorem blk_nds3 (s : MachineData) (w1 w3 : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64) (hr13 : s.regs.r13.toBitVec = w1.setWidth 64) :
    At 389 s (Post (if w3.toInt < w1.toInt then 420 else 391) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 391-392: `w3 < w2`? -/
theorem blk_nds4 (s : MachineData) (w2 w3 : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64) (hr14 : s.regs.r14.toBitVec = w2.setWidth 64) :
    At 391 s (Post (if w3.toInt < w2.toInt then 398 else 393) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 399-404, `w3 < w2`: `lab[j] = lab[v2]; lab[v2] = x; v3 = v2 + 1; w2 = w3`. -/
theorem blk_nd60 (s : MachineData) (LAB : BitVec 64) (j x v2 : Nat) (y w3 : BitVec 32) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hv2 : v2 + 1 < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (hrbx : s.regs.rbx.toBitVec = w3.setWidth 64)
    (hy : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v2)) 4 = some (y.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y.toInt)
      (LAB + BitVec.ofNat 64 (4 * v2)) 4).isSome) :
    At 398 s (Post 393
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

/-- Instructions 406-413, `w3 = w1`: `lab[j] = lab[v3]; lab[v3] = lab[v2]; lab[v2] = x; ++v2; ++v3`. -/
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
    At 405 s (Post 393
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

/-- Instructions 415-419, `w3 = w2`: `lab[j] = lab[v3]; lab[v3] = x; ++v3`. -/
theorem blk_nd58 (s : MachineData) (LAB : BitVec 64) (j x v3 : Nat) (y3 : BitVec 32) (hj : j < 2 ^ 31)
    (hx : x < 2 ^ 31) (hv3 : v3 + 1 < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (hy3 : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v3)) 4 = some (y3.toNat : Int))
    (hm1 : (Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 y3.toInt)
      (LAB + BitVec.ofNat 64 (4 * v3)) 4).isSome) :
    At 414 s (Post 393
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

/-- Instructions 421-430, `w3 < w1`: `lab[j] = lab[v2]; lab[v2] = lab[v1]; lab[v1] = x;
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
    At 420 s (Post 393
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

/-- Instructions 432-441: `longcode` back; `MASH(MASH(longcode, w1), v2)`; `j == v2`? -/
theorem blk_nd62 (s : MachineData) (A : BitVec 64) (L j v2 : Nat) (W1 : Int) (hL : L < 2 ^ 31)
    (hj : j < 2 ^ 31) (hv2 : v2 < 2 ^ 31)
    (hz8 : s.zmms.zmm8 = vx (BitVec.ofNat 64 L)) (hz6 : s.zmms.zmm6 = vx A)
    (hr13 : s.regs.r13.toBitVec = (BitVec.ofInt 32 W1).setWidth 64)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 v2) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j) :
    At 431 s (Post (if j = v2 then 356 else 442)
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

end NautyVerified.Hybrid.SgAsm
