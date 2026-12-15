import SgBlocksC

/-!
# Blocks of `refine_sg_pure`: the trivial hit pass
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

variable [Kraken.WellFormedLayout sg]

/-- Instructions 96-99: park `longcode` and `nactive`; is the splitter trivial? -/
theorem blk_m1ok (s : MachineData) (b : Bool) (hr14 : s.regs.r14.toBitVec = flag b) :
    At 95 s (Post (if b then 100 else 169) s.regs
      { s.zmms with zmm8 := vx s.regs.rbx.toBitVec, zmm9 := vx s.regs.rbp.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr14, BitVec.and_self]
          cases b
          · simp only [flag, Bool.false_eq_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [flag, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 117-131: the splitter's row: `rsi = e + v[x]`, `ecx = d[x]` for
    `x = lab[isplit]`; the marks, `n`, `hitcells = 0`. -/
theorem blk_thinit (s : MachineData) (A LAB VP EP DP VM1 VM2 : BitVec 64) (c x : Nat) (vx' : BitVec 64)
    (dx m1 m2 : BitVec 32) (n : Nat) (hx : x < 2 ^ 31) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = LAB) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 c)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * c)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (VP.toNat : Int))
    (hv : Mem.loadInt s.dmem (VP + BitVec.ofNat 64 (8 * x)) 8 = some (vx'.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (EP.toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (DP.toNat : Int))
    (hd : Mem.loadInt s.dmem (DP + BitVec.ofNat 64 (4 * x)) 4 = some (dx.toNat : Int))
    (h80 : Mem.loadInt s.dmem (A + 80#64) 8 = some (VM1.toNat : Int))
    (h88 : Mem.loadInt s.dmem (A + 88#64) 8 = some (VM2.toNat : Int))
    (h152 : Mem.loadInt s.dmem (A + 152#64) 4 = some (m1.toNat : Int))
    (h156 : Mem.loadInt s.dmem (A + 156#64) 4 = some (m2.toNat : Int))
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 116 s (Post (if dx.toInt ≤ 0 then 163 else 132)
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 x), rsi := .ofBitVec (EP + vx' * 4#64), rdx := .ofBitVec DP,
          rcx := .ofBitVec (dx.setWidth 64), r8 := .ofBitVec VM1, r9 := .ofBitVec VM2,
          r11 := .ofBitVec (m1.setWidth 64), rbx := .ofBitVec (m2.setWidth 64),
          r14 := .ofBitVec (BitVec.ofNat 64 n), rbp := .ofBitVec 0#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hr13]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h24
    kstep 1
    case hread => tactic => knorm [signExtend_ofNat x hx, ofInt_toNat]; exact kread hv
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 1
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h32
    kstep 1
    case hread => tactic => knorm [signExtend_ofNat x hx, ofInt_toNat]; exact kread hd
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h88
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h152
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h156
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h132
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hA, BitVec.and_self, BitVec.xor_self, BitVec.setWidth_zero, ofInt_toNat, signExtend_ofNat x hx, sw32_64', test_le0, setWidth_ofNat' n (by omega)]
          by_cases h : dx.toInt ≤ 0
          · simp only [h, decide_true, ↓reduceIte]
            simp only [Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp only [Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem and1_eq0 (n : Nat) : (BitVec.ofNat 64 n &&& 1#64 == 0#64) = decide (n % 2 = 0) := by
  have : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show 1 % 2 ^ 64 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [this]
  by_cases h : n % 2 = 0
  · simp [h]
  · have : n % 2 = 1 := by omega
    simp [this]

theorem pred2_32 (c : Nat) (h1 : 2 ≤ c) (h2 : c < 2 ^ 32) :
    BitVec.ofNat 32 c - 2#32 = BitVec.ofNat 32 (c - 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h2, show 2 % 2 ^ 32 = 2 from rfl]
  omega

/-- `ja` after `subl $k`: unsigned `d > k` (as `ja32` in `SgBmBlocks`). -/
theorem ja32s (d k : Nat) (hd : d < 2 ^ 32) (hk : k < 2 ^ 32) :
    (!((BitVec.ofNat 32 d - BitVec.ofNat 32 k).unsigned != (BitVec.ofNat 32 d).unsigned - (BitVec.ofNat 32 k).unsigned) &&
      !(BitVec.ofNat 32 d - BitVec.ofNat 32 k == 0#32)) = decide (k < d) := by
  simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hk]
  rw [sub_beq0]
  by_cases h : k < d
  · have e1 : (2 ^ 32 - k + d) % 2 ^ 32 = d - k := by omega
    have e2 : BitVec.ofNat 32 d ≠ BitVec.ofNat 32 k := fun e => by
      have := congrArg BitVec.toNat e; simp at this; omega
    simp only [e1, e2, h, decide_true, decide_false]
    simp; omega
  · by_cases h' : k = d
    · subst h'; simp
    · have e1 : (2 ^ 32 - k + d) % 2 ^ 32 = 2 ^ 32 - k + d := by omega
      simp only [e1, h, decide_false]
      simp; omega

/-- Instructions 133-134: is the degree `k` even? -/
theorem blk_thpar (s : MachineData) (k : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) :
    At 132 s (Post (if k % 2 = 0 then 137 else 134) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 135-137: odd `k`: `rsi -= 4`, `k + 1`, into the second half `.Lth1`. -/
theorem blk_thodd (s : MachineData) (P0 : BitVec 64) (k : Nat) (hk : k + 1 ≤ 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P0) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) :
    At 134 s (Post 148 { s.regs with rsi := .ofBitVec (P0 - 4#64), rcx := .ofBitVec (BitVec.ofNat 64 (k + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrsi, hrcx, setWidth_ofNat k (by omega), succ32, setWidth_ofNat' (k + 1) (by omega)]
      kfin

/-- Instructions 138-142: `j = e[p]`, `vm2[j] = mv2`, `c = cst[j]`; is `c = n`? -/
theorem blk_th1a (s : MachineData) (P0 VM2 CST : BitVec 64) (j c n : Nat) (m2 : BitVec 32) (hj : j < 2 ^ 31)
    (hc : c < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P0) (hr9 : s.regs.r9.toBitVec = VM2) (hr10 : s.regs.r10.toBitVec = CST)
    (hrbx : s.regs.rbx.toBitVec = m2.setWidth 64) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n)
    (he : Mem.loadInt s.dmem P0 4 = some ((BitVec.ofNat 32 j).toNat : Int))
    (hm : (Mem.loadInt s.dmem (VM2 + BitVec.ofNat 64 (2 * j)) 2).isSome)
    (hcst : Mem.loadInt (Mem.storeInt s.dmem (VM2 + BitVec.ofNat 64 (2 * j)) 2 (m2.setWidth 16).toInt)
      (CST + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 137 s (Post (if c = n then 148 else 143)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 j), rdx := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms (Mem.storeInt s.dmem (VM2 + BitVec.ofNat 64 (2 * j)) 2 (m2.setWidth 16).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi]; exact kread he
    kstep 1
    case mapped => tactic => knorm [hr9, signExtend_ofNat j hj]; exact hm
    kstep 1
    case hread => tactic => knorm [hr9, hr10, ofNat16_u _ _ hrbx, signExtend_ofNat j hj]; exact kread hcst
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr9, hr10, ofNat16_u _ _ hrbx, hr14, hrsi, signExtend_ofNat j hj, signExtend_ofNat c hc,
            ofInt_toNat32, setWidth_ofNat c (by omega), setWidth_ofNat n (by omega), beq_ofNat32_sub c n (by omega) (by omega)]
          by_cases h : c = n
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 144-145: is `vm1[c] = mv1`? -/
theorem blk_th2a (s : MachineData) (VM1 : BitVec 64) (c : Nat) (m1 : BitVec 32) (u : BitVec 16)
    (hr8 : s.regs.r8.toBitVec = VM1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hr11 : s.regs.r11.toBitVec = m1.setWidth 64)
    (hu : Mem.loadInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 = some (u.toNat : Int)) :
    At 143 s (Post (if u = m1.setWidth 16 then 148 else 145) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hu
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr11, ofNat16_u _ _ hr11, sub_beq0]
          by_cases h : u = m1.setWidth 16
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 146-148: `vm1[c] = mv1`, `hcl[hitcells++] = c`. -/
theorem blk_th3a (s : MachineData) (VM1 HCL : BitVec 64) (c hc : Nat) (m1 : BitVec 32) (hc1 : hc + 1 < 2 ^ 31)
    (hcc : c < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = VM1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hr11 : s.regs.r11.toBitVec = m1.setWidth 64) (hr12 : s.regs.r12.toBitVec = HCL)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 hc)
    (hm1 : (Mem.loadInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
      (HCL + BitVec.ofNat 64 (4 * hc)) 4).isSome) :
    At 145 s (Post 148 { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (hc + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
        (HCL + BitVec.ofNat 64 (4 * hc)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr8, hrdx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr8, hrdx, hr12, hrbp, ofNat16_u _ _ hr11]; exact hm2
    kstep 1
    tactic =>
      knorm [hr8, hrdx, hr12, hrbp, ofNat16_u _ _ hr11, setWidth_ofNat c (by omega), setWidth_ofNat hc (by omega),
        succ32, setWidth_ofNat' (hc + 1) (by omega)]
      kfin

/-- Instructions 149-153: `j = e[p + 1]`, `vm2[j] = mv2`, `c = cst[j]`; is `c = n`? -/
theorem blk_th1b (s : MachineData) (P0 VM2 CST : BitVec 64) (j c n : Nat) (m2 : BitVec 32) (hj : j < 2 ^ 31)
    (hc : c < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P0) (hr9 : s.regs.r9.toBitVec = VM2) (hr10 : s.regs.r10.toBitVec = CST)
    (hrbx : s.regs.rbx.toBitVec = m2.setWidth 64) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n)
    (he : Mem.loadInt s.dmem (P0 + 4#64) 4 = some ((BitVec.ofNat 32 j).toNat : Int))
    (hm : (Mem.loadInt s.dmem (VM2 + BitVec.ofNat 64 (2 * j)) 2).isSome)
    (hcst : Mem.loadInt (Mem.storeInt s.dmem (VM2 + BitVec.ofNat 64 (2 * j)) 2 (m2.setWidth 16).toInt)
      (CST + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 148 s (Post (if c = n then 159 else 154)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 j), rdx := .ofBitVec (BitVec.ofNat 64 c) }
      s.zmms (Mem.storeInt s.dmem (VM2 + BitVec.ofNat 64 (2 * j)) 2 (m2.setWidth 16).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi]; exact kread he
    kstep 1
    case mapped => tactic => knorm [hr9, signExtend_ofNat j hj]; exact hm
    kstep 1
    case hread => tactic => knorm [hr9, hr10, ofNat16_u _ _ hrbx, signExtend_ofNat j hj]; exact kread hcst
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr9, hr10, ofNat16_u _ _ hrbx, hr14, hrsi, signExtend_ofNat j hj, signExtend_ofNat c hc,
            ofInt_toNat32, setWidth_ofNat c (by omega), setWidth_ofNat n (by omega), beq_ofNat32_sub c n (by omega) (by omega)]
          by_cases h : c = n
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 155-156: is `vm1[c] = mv1`? -/
theorem blk_th2b (s : MachineData) (VM1 : BitVec 64) (c : Nat) (m1 : BitVec 32) (u : BitVec 16)
    (hr8 : s.regs.r8.toBitVec = VM1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hr11 : s.regs.r11.toBitVec = m1.setWidth 64)
    (hu : Mem.loadInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 = some (u.toNat : Int)) :
    At 154 s (Post (if u = m1.setWidth 16 then 159 else 156) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrdx]; exact kread hu
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr11, ofNat16_u _ _ hr11, sub_beq0]
          by_cases h : u = m1.setWidth 16
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 157-159: `vm1[c] = mv1`, `hcl[hitcells++] = c`. -/
theorem blk_th3b (s : MachineData) (VM1 HCL : BitVec 64) (c hc : Nat) (m1 : BitVec 32) (hc1 : hc + 1 < 2 ^ 31)
    (hcc : c < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = VM1) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c)
    (hr11 : s.regs.r11.toBitVec = m1.setWidth 64) (hr12 : s.regs.r12.toBitVec = HCL)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 hc)
    (hm1 : (Mem.loadInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
      (HCL + BitVec.ofNat 64 (4 * hc)) 4).isSome) :
    At 156 s (Post 159 { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (hc + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (VM1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
        (HCL + BitVec.ofNat 64 (4 * hc)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr8, hrdx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr8, hrdx, hr12, hrbp, ofNat16_u _ _ hr11]; exact hm2
    kstep 1
    tactic =>
      knorm [hr8, hrdx, hr12, hrbp, ofNat16_u _ _ hr11, setWidth_ofNat c (by omega), setWidth_ofNat hc (by omega),
        succ32, setWidth_ofNat' (hc + 1) (by omega)]
      kfin

/-- Instructions 160-162: `rsi += 8`; `(k -= 2) > 0` (unsigned, `ja`)? -/
theorem blk_th4 (s : MachineData) (P0 : BitVec 64) (k : Nat) (hk1 : 2 ≤ k) (hk : k ≤ 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P0) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) :
    At 159 s (Post (if 2 < k then 137 else 163)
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


/-- Instructions 164-168: reload `lab`, `ptn`, `hits`; `trivsplit = 1`; to `.Lsort`. -/
theorem blk_thdone (s : MachineData) (A LAB PTN HITS : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (h0 : Mem.loadInt s.dmem A 8 = some (LAB.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (PTN.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (HITS.toNat : Int)) :
    At 163 s (Post 246
      { s.regs with r8 := .ofBitVec LAB, r9 := .ofBitVec PTN, r11 := .ofBitVec HITS, r14 := .ofBitVec 1#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h0
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h64
    kstep 2
    tactic =>
      knorm [hA, ofInt_toNat]
      kfin

end NautyVerified.Hybrid.SgAsm
