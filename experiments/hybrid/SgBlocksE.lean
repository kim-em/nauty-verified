import SgBlocksD

/-!
# Blocks of `refine_sg_pure`: the nontrivial hit pass
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem rdx_ntz (k : Nat) (hk : k + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 ((BitVec.ofNat 64 k).toNat + 1)) = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), setWidth_ofNat' (k + 1) (by omega)]

theorem addr_ntz (P : BitVec 64) (k : Nat) (hk : k + 1 < 2 ^ 32) :
    P + BitVec.setWidth 64 (BitVec.ofNat 32 ((BitVec.ofNat 64 k).toNat + 1)) * 4#64 + BitVec.ofInt 64 (-4 : Int64).toInt =
      P + BitVec.ofNat 64 (4 * k) := by
  rw [rdx_ntz k hk, addr_m4z P (k + 1) (by omega), Nat.add_sub_cancel]

variable [Kraken.WellFormedLayout sg]

/-- Instructions 170-174: `n`, `vm1`, `hitcells = 0`; park the struct pointer; `mv1` in `edi`. -/
theorem blk_ntinit (s : MachineData) (A VM1 : BitVec 64) (m1 : BitVec 32) (n : Nat) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h80 : Mem.loadInt s.dmem (A + 80#64) 8 = some (VM1.toNat : Int))
    (h152 : Mem.loadInt s.dmem (A + 152#64) 4 = some (m1.toNat : Int)) :
    At 169 s (Post 175
      { s.regs with r14 := .ofBitVec (BitVec.ofNat 64 n), rbx := .ofBitVec VM1, rbp := .ofBitVec 0#64,
                    rdi := .ofBitVec (m1.setWidth 64) }
      { s.zmms with zmm6 := vx A } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h132
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 2
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h152
    kstep 0
    tactic =>
      knorm [hA, ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero, setWidth_ofNat' n (by omega), sw32_64']
      kfin

/-- Instructions 176-185: the row of `x = lab[i]`: `rsi = e + v[x]`, `ecx = d[x]`. -/
theorem blk_nto (s : MachineData) (A LAB VP EP DP : BitVec 64) (i x : Nat) (vx' : BitVec 64) (dx : BitVec 32)
    (hx : x < 2 ^ 31) (hz6 : s.zmms.zmm6 = vx A) (hr8 : s.regs.r8.toBitVec = LAB)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 i)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (VP.toNat : Int))
    (hv : Mem.loadInt s.dmem (VP + BitVec.ofNat 64 (8 * x)) 8 = some (vx'.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (EP.toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (DP.toNat : Int))
    (hd : Mem.loadInt s.dmem (DP + BitVec.ofNat 64 (4 * x)) 4 = some (dx.toNat : Int)) :
    At 175 s (Post (if dx.toInt ≤ 0 then 213 else 186)
      { s.regs with
          rcx := .ofBitVec (dx.setWidth 64), rax := .ofBitVec (BitVec.ofNat 64 x), rsi := .ofBitVec (EP + vx' * 4#64),
          rdx := .ofBitVec DP }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hr8, hr13]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hz6, vx_low]; exact kread h24
    kstep 1
    case hread => tactic => knorm [signExtend_ofNat x hx, ofInt_toNat]; exact kread hv
    kstep 1
    case hread => tactic => knorm [hz6, vx_low]; exact kread h40
    kstep 1
    kstep 1
    case hread => tactic => knorm [hz6, vx_low]; exact kread h32
    kstep 1
    case hread => tactic => knorm [signExtend_ofNat x hx, ofInt_toNat]; exact kread hd
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hz6, vx_low, BitVec.and_self, ofInt_toNat, signExtend_ofNat x hx, sw32_64', test_le0]
          by_cases h : dx.toInt ≤ 0
          · simp only [h, decide_true, ↓reduceIte]
            simp only [Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp only [Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 187-188: is the degree `k` even? -/
theorem blk_ntpar (s : MachineData) (k : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) :
    At 186 s (Post (if k % 2 = 0 then 191 else 188) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx]
      rw [and1_eq0]
      by_cases h : k % 2 = 0
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 189-191: odd `k`: `rsi -= 4`, `k + 1`, into the second half `.Lnti1`. -/
theorem blk_ntodd (s : MachineData) (P0 : BitVec 64) (k : Nat) (hk : k + 1 ≤ 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P0) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) :
    At 188 s (Post 200 { s.regs with rsi := .ofBitVec (P0 - 4#64), rcx := .ofBitVec (BitVec.ofNat 64 (k + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrsi, hrcx, setWidth_ofNat k (by omega), succ32, setWidth_ofNat' (k + 1) (by omega)]
      kfin

/-- Instructions 192-195: `j = e[p]`, `c = cst[j]`; is `c = n`? -/
theorem blk_nti1a (s : MachineData) (P0 CST : BitVec 64) (j c n : Nat) (hj : j < 2 ^ 31)
    (hc : c < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P0) (hr10 : s.regs.r10.toBitVec = CST)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n)
    (he : Mem.loadInt s.dmem P0 4 = some ((BitVec.ofNat 32 j).toNat : Int))
    (hcst : Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 191 s (Post (if c = n then 200 else 196)
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 j), rdx := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi]; exact kread he
    kstep 1
    case hread => tactic => knorm [hr10, signExtend_ofNat j hj, ofInt_toNat32]; exact kread hcst
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr10, hr14, hrsi, signExtend_ofNat j hj, signExtend_ofNat c hc,
            ofInt_toNat32, setWidth_ofNat c (by omega), setWidth_ofNat n (by omega), beq_ofNat32_sub c n (by omega) (by omega)]
          by_cases h : c = n
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 196-197: is `vm1[c] ≠ mv1`? -/
theorem blk_nti2a (s : MachineData) (VM1 : BitVec 64) (c : Nat) (m1 : BitVec 32) (u : BitVec 16)
    (hrbx : s.regs.rbx.toBitVec = VM1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hrdi : s.regs.rdi.toBitVec = m1.setWidth 64)
    (hu : Mem.loadInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 = some (u.toNat : Int)) :
    At 196 s (Post (if u = m1.setWidth 16 then 198 else 220) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hrdx]; exact kread hu
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdi, ofNat16_u _ _ hrdi, sub_beq0]
          by_cases h : u = m1.setWidth 16
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instruction 199: `++hits[j]`. -/
theorem blk_ntinc0 (s : MachineData) (HITS : BitVec 64) (j : Nat) (w : BitVec 32)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j) (hr11 : s.regs.r11.toBitVec = HITS)
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * j)) 4 = some (w.toNat : Int)) :
    At 198 s (Post 200 s.regs s.zmms (Mem.storeInt s.dmem (HITS + BitVec.ofNat 64 (4 * j)) 4 (w + 1#32).toInt)
      s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrax, hr11]; exact kread hw
    kstep 0
    tactic => knorm [hrax, hr11]; rw [hw]; rfl
    kstep 0
    tactic =>
      knorm [hrax, hr11]
      kfin

/-- Instructions 201-204: `j = e[p + 1]`, `c = cst[j]`; is `c = n`? -/
theorem blk_nti1b (s : MachineData) (P0 CST : BitVec 64) (j c n : Nat) (hj : j < 2 ^ 31)
    (hc : c < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P0) (hr10 : s.regs.r10.toBitVec = CST)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n)
    (he : Mem.loadInt s.dmem (P0 + 4#64) 4 = some ((BitVec.ofNat 32 j).toNat : Int))
    (hcst : Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 200 s (Post (if c = n then 209 else 205)
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 j), rdx := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi]; exact kread he
    kstep 1
    case hread => tactic => knorm [hr10, signExtend_ofNat j hj, ofInt_toNat32]; exact kread hcst
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr10, hr14, hrsi, signExtend_ofNat j hj, signExtend_ofNat c hc,
            ofInt_toNat32, setWidth_ofNat c (by omega), setWidth_ofNat n (by omega), beq_ofNat32_sub c n (by omega) (by omega)]
          by_cases h : c = n
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 205-206: is `vm1[c] ≠ mv1`? -/
theorem blk_nti2b (s : MachineData) (VM1 : BitVec 64) (c : Nat) (m1 : BitVec 32) (u : BitVec 16)
    (hrbx : s.regs.rbx.toBitVec = VM1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hrdi : s.regs.rdi.toBitVec = m1.setWidth 64)
    (hu : Mem.loadInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 = some (u.toNat : Int)) :
    At 205 s (Post (if u = m1.setWidth 16 then 207 else 233) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx, hrdx]; exact kread hu
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdi, ofNat16_u _ _ hrdi, sub_beq0]
          by_cases h : u = m1.setWidth 16
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instruction 208: `++hits[j]`. -/
theorem blk_ntinc1 (s : MachineData) (HITS : BitVec 64) (j : Nat) (w : BitVec 32)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j) (hr11 : s.regs.r11.toBitVec = HITS)
    (hw : Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * j)) 4 = some (w.toNat : Int)) :
    At 207 s (Post 209 s.regs s.zmms (Mem.storeInt s.dmem (HITS + BitVec.ofNat 64 (4 * j)) 4 (w + 1#32).toInt)
      s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrax, hr11]; exact kread hw
    kstep 0
    tactic => knorm [hrax, hr11]; rw [hw]; rfl
    kstep 0
    tactic =>
      knorm [hrax, hr11]
      kfin

/-- Instructions 210-212: `rsi += 8`; `(k -= 2) > 0` (unsigned, `ja`)? -/
theorem blk_ntn (s : MachineData) (P0 : BitVec 64) (k : Nat) (hk1 : 2 ≤ k) (hk : k ≤ 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P0) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) :
    At 209 s (Post (if 2 < k then 191 else 213)
      { s.regs with rsi := .ofBitVec (8#64 + P0), rcx := .ofBitVec (BitVec.ofNat 64 (k - 2)) }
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
          knorm [hrcx, hrsi]
          rw [setWidth_ofNat k (by omega), ja32s k 2 (by omega) (by omega),
            pred2_32 k hk1 (by omega), setWidth_ofNat' (k - 2) (by omega)]
          by_cases h : 2 < k
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 214-216: `ptn[i++] > level`? -/
theorem blk_ntnext (s : MachineData) (PTN : BitVec 64) (i : Nat) (p l : BitVec 32)
    (hr9 : s.regs.r9.toBitVec = PTN) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 i)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hp : Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * i)) 4 = some (p.toNat : Int)) :
    At 213 s (Post (if l.toInt < p.toInt then 175 else 217) { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hr13]; exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 2
        tactic =>
          subst hS
          knorm [hr9, hr13, hr15, sw32_64', ofInt_toNat, i64_one, succ64', succ64]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : l.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 217-219: restore the struct pointer; `trivsplit = 0`; to `.Lsort`. -/
theorem blk_ntend (s : MachineData) (A : BitVec 64) (hz6 : s.zmms.zmm6 = vx A) :
    At 217 s (Post 246 { s.regs with rdi := .ofBitVec A, r14 := .ofBitVec 0#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hz6, vx_low, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 221-224: `vm1[c] = mv1`, `hcl[hitcells++] = c`; park the count. -/
theorem blk_ntnew0 (s : MachineData) (VM1 HCL : BitVec 64) (c hc : Nat) (m1 : BitVec 32) (hc1 : hc + 1 < 2 ^ 31)
    (hcc : c < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = VM1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hrdi : s.regs.rdi.toBitVec = m1.setWidth 64) (hr12 : s.regs.r12.toBitVec = HCL)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 hc)
    (hm1 : (Mem.loadInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
      (HCL + BitVec.ofNat 64 (4 * hc)) 4).isSome) :
    At 220 s (Post 225 { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (hc + 1)) }
      { s.zmms with zmm7 := vx s.regs.rcx.toBitVec }
      (Mem.storeInt (Mem.storeInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
        (HCL + BitVec.ofNat 64 (4 * hc)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hrdx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hrbx, hrdx, hr12, hrbp, ofNat16_u _ _ hrdi]; exact hm2
    kstep 2
    tactic =>
      knorm [hrbx, hrdx, hr12, hrbp, ofNat16_u _ _ hrdi, setWidth_ofNat c (by omega), setWidth_ofNat hc (by omega),
        succ32, setWidth_ofNat' (hc + 1) (by omega)]
      kfin

/-- Instructions 226-230: `hits[lab[k]] = 0`; `ptn[k++] > level`? -/
theorem blk_ntz0 (s : MachineData) (LAB HITS PTN : BitVec 64) (k y : Nat) (p l : BitVec 32) (hk : k + 1 < 2 ^ 31)
    (hy : y < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hr11 : s.regs.r11.toBitVec = HITS) (hr9 : s.regs.r9.toBitVec = PTN)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofNat 32 y).toNat : Int))
    (hm : (Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4 0) (PTN + BitVec.ofNat 64 (4 * k)) 4 =
      some (p.toNat : Int)) :
    At 225 s (Post (if l.toInt < p.toInt then 225 else 231)
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 y), rdx := .ofBitVec (BitVec.ofNat 64 (k + 1)) }
      s.zmms (Mem.storeInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hl
    kstep 1
    case mapped => tactic => knorm [hr11, signExtend_ofNat y hy, ofInt_toNat32]; exact hm
    kstep 1
    kstep 1
    case hread => tactic =>
      knorm [hr9, hr11, hrdx, signExtend_ofNat y hy, ofInt_toNat32, setWidth_ofNat k (by omega), succ32, setWidth_ofNat' (k + 1) (by omega)]
      rw [addr_ntz PTN k (by omega)]
      exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr8, hr9, hr11, hrdx, hr15, sw32_64', signExtend_ofNat y hy, ofInt_toNat32, rdx_ntz k (by omega), setWidth_ofNat k (by omega), succ32, setWidth_ofNat' (k + 1) (by omega),
            setWidth_ofNat' y (by omega), ofInt_toNat]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : l.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 231-232: restore the count; back to `++hits[j]` (`.Lntinc0`). -/
theorem blk_ntzend0 (s : MachineData) (X : BitVec 64) (hz7 : s.zmms.zmm7 = vx X) :
    At 231 s (Post 198 { s.regs with rcx := .ofBitVec X } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hz7, vx_low]
      kfin

/-- Instructions 234-237: `vm1[c] = mv1`, `hcl[hitcells++] = c`; park the count. -/
theorem blk_ntnew1 (s : MachineData) (VM1 HCL : BitVec 64) (c hc : Nat) (m1 : BitVec 32) (hc1 : hc + 1 < 2 ^ 31)
    (hcc : c < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = VM1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hrdi : s.regs.rdi.toBitVec = m1.setWidth 64) (hr12 : s.regs.r12.toBitVec = HCL)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 hc)
    (hm1 : (Mem.loadInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
      (HCL + BitVec.ofNat 64 (4 * hc)) 4).isSome) :
    At 233 s (Post 238 { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (hc + 1)) }
      { s.zmms with zmm7 := vx s.regs.rcx.toBitVec }
      (Mem.storeInt (Mem.storeInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
        (HCL + BitVec.ofNat 64 (4 * hc)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hrdx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hrbx, hrdx, hr12, hrbp, ofNat16_u _ _ hrdi]; exact hm2
    kstep 2
    tactic =>
      knorm [hrbx, hrdx, hr12, hrbp, ofNat16_u _ _ hrdi, setWidth_ofNat c (by omega), setWidth_ofNat hc (by omega),
        succ32, setWidth_ofNat' (hc + 1) (by omega)]
      kfin

/-- Instructions 239-243: `hits[lab[k]] = 0`; `ptn[k++] > level`? -/
theorem blk_ntz1 (s : MachineData) (LAB HITS PTN : BitVec 64) (k y : Nat) (p l : BitVec 32) (hk : k + 1 < 2 ^ 31)
    (hy : y < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = LAB) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hr11 : s.regs.r11.toBitVec = HITS) (hr9 : s.regs.r9.toBitVec = PTN)
    (hr15 : s.regs.r15.toBitVec = l.setWidth 64)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofNat 32 y).toNat : Int))
    (hm : (Mem.loadInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4 0) (PTN + BitVec.ofNat 64 (4 * k)) 4 =
      some (p.toNat : Int)) :
    At 238 s (Post (if l.toInt < p.toInt then 238 else 244)
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 y), rdx := .ofBitVec (BitVec.ofNat 64 (k + 1)) }
      s.zmms (Mem.storeInt s.dmem (HITS + BitVec.ofNat 64 (4 * y)) 4 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hl
    kstep 1
    case mapped => tactic => knorm [hr11, signExtend_ofNat y hy, ofInt_toNat32]; exact hm
    kstep 1
    kstep 1
    case hread => tactic =>
      knorm [hr9, hr11, hrdx, signExtend_ofNat y hy, ofInt_toNat32, setWidth_ofNat k (by omega), succ32, setWidth_ofNat' (k + 1) (by omega)]
      rw [addr_ntz PTN k (by omega)]
      exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr8, hr9, hr11, hrdx, hr15, sw32_64', signExtend_ofNat y hy, ofInt_toNat32, rdx_ntz k (by omega), setWidth_ofNat k (by omega), succ32, setWidth_ofNat' (k + 1) (by omega),
            setWidth_ofNat' y (by omega), ofInt_toNat]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : l.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 244-245: restore the count; back to `++hits[j]` (`.Lntinc1`). -/
theorem blk_ntzend1 (s : MachineData) (X : BitVec 64) (hz7 : s.zmms.zmm7 = vx X) :
    At 244 s (Post 207 { s.regs with rcx := .ofBitVec X } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hz7, vx_low]
      kfin

end NautyVerified.Hybrid.SgAsm
