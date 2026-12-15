import SgBlocksA

/-!
# Blocks of `refine_sg_pure`: the entry and `CELLSTART`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- The low four bytes of an eight-byte load. -/
theorem load_low (m : DataMem) (a : BitVec 64) (v : Int) (h : Mem.loadInt m a 8 = some v) :
    Mem.loadInt m a 4 = some (v % 2 ^ 32) := by
  unfold Mem.loadInt Mem.loadBytes at *
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id] at *
  simp at *
  generalize m[a]? = o0 at *
  generalize m[a + 1#64]? = o1 at *
  generalize m[a + 2#64]? = o2 at *
  generalize m[a + 3#64]? = o3 at *
  generalize m[a + 4#64]? = o4 at *
  generalize m[a + 5#64]? = o5 at *
  generalize m[a + 6#64]? = o6 at *
  generalize m[a + 7#64]? = o7 at *
  rcases o0 with _ | b0 <;> rcases o1 with _ | b1 <;> rcases o2 with _ | b2 <;> rcases o3 with _ | b3 <;>
    rcases o4 with _ | b4 <;> rcases o5 with _ | b5 <;> rcases o6 with _ | b6 <;> rcases o7 with _ | b7 <;>
    simp at h
  subst h
  simp [Int.ofBytes]
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  omega

variable [Kraken.WellFormedLayout sg]

/-- Instructions 1-16: park the callee-saved registers, load the table registers,
    `longcode`, `nactive` and `level`; skip `CELLSTART` if `init` is zero. -/
theorem blk_entry (s : MachineData) (A lab ptn cst hits hcl : BitVec 64) (lc na lv ini : BitVec 32)
    (hA : s.regs.rdi.toBitVec = A)
    (h0 : Mem.loadInt s.dmem A 8 = some (lab.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (ptn.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (cst.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (hits.toNat : Int))
    (h72 : Mem.loadInt s.dmem (A + 72#64) 8 = some (hcl.toNat : Int))
    (h120 : Mem.loadInt s.dmem (A + 120#64) 4 = some (lc.toNat : Int))
    (h140 : Mem.loadInt s.dmem (A + 140#64) 4 = some (na.toNat : Int))
    (h128 : Mem.loadInt s.dmem (A + 128#64) 4 = some (lv.toNat : Int))
    (h144 : Mem.loadInt s.dmem (A + 144#64) 4 = some (ini.toNat : Int)) :
    At 0 s (Post (if ini = 0 then 38 else 17)
      { s.regs with
          r8 := .ofBitVec lab, r9 := .ofBitVec ptn, r10 := .ofBitVec cst, r11 := .ofBitVec hits,
          r12 := .ofBitVec hcl, rbx := .ofBitVec (lc.setWidth 64), rbp := .ofBitVec (na.setWidth 64),
          r15 := .ofBitVec (lv.setWidth 64) }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec,
          zmm4 := vx s.regs.r14.toBitVec, zmm5 := vx s.regs.r15.toBitVec }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 7
    case hread => tactic => knorm [hA]; exact kread h0
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h48
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h64
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h72
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h120
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h140
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h128
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h144
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hA, ofInt_toNat, ofInt_toNat32, BitVec.sub_zero]
          by_cases h : ini = 0
          · simp only [h, beq_self_eq_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · have : (ini == 0#32) = false := by simpa using h
            simp only [h, this, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 17-18: `ecx = n`, `i = 0`. -/
theorem blk_csinit (s : MachineData) (A : BitVec 64) (n : Nat) (hn : n < 2 ^ 31) (hA : s.regs.rdi.toBitVec = A)
    (h132 : Mem.loadInt s.dmem (A + 132#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 17 s (Post 19
      { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 n), rax := .ofBitVec (BitVec.ofNat 64 0) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h132
    kstep 1
    tactic =>
      knorm [hA, setWidth_ofNat' n (by omega), BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instruction 19: to the `CELLSTART` loop test `.Lcst`. -/
theorem blk_csjmp (s : MachineData) : At 19 s (Post 35 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 36-37: continue `CELLSTART` at `.Lcs` if `i < n`. -/
theorem blk_cs (s : MachineData) (n i : Nat) (hn : n < 2 ^ 31) (hi : i < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) :
    At 35 s (Post (if i < n then 29 else 38) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrcx, hrax, setWidth_ofNat i (by omega), setWidth_ofNat n (by omega)]
          rw [l32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hi, toInt_ofNat32 _ hn,
            show decide ((i : Int) < n) = decide (i < n) from by simp only [decide_eq_decide]; omega]
          by_cases h : i < n
          · simp only [h, decide_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 30-32: `rdx = lab[i]`; is `ptn[i] > level`? -/
theorem blk_csptn (s : MachineData) (LAB PT : BitVec 64) (i j : Nat) (lv p : BitVec 32) (hj : j < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hr8 : s.regs.r8.toBitVec = LAB)
    (hr9 : s.regs.r9.toBitVec = PT) (hr15 : s.regs.r15.toBitVec = lv.setWidth 64)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 j).toNat : Int))
    (hp : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * i)) 4 = some (p.toNat : Int)) :
    At 29 s (Post (if lv.toInt < p.toInt then 20 else 33)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 j) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrax, hr8]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hrax, hr9]; exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, sw32_64', ofInt_toNat32, signExtend_ofNat j hj]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 33-34: a singleton cell, `cst[lab[i]] = n`; `i++`. -/
theorem blk_cssing (s : MachineData) (CST : BitVec 64) (i j n : Nat) (hi : i + 1 < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hr10 : s.regs.r10.toBitVec = CST) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n)
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * j)) 4).isSome) :
    At 33 s (Post 35 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * j)) 4 (BitVec.ofNat 32 n).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdx, hr10]; exact hm
    kstep 1
    tactic =>
      knorm [hrdx, hr10, hrcx, hrax, setWidth_ofNat i (by omega), setWidth_ofNat n (by omega), succ32,
        setWidth_ofNat' (i + 1) (by omega)]
      kfin

/-- Instruction 21: the start of a nonsingleton cell, `esi = i`. -/
theorem blk_csrun (s : MachineData) (i : Nat) (hi : i < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) :
    At 20 s (Post 22 { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 i) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrax, setWidth_ofNat i (by omega), setWidth_ofNat' i (by omega)]
      kfin

/-- Instructions 23-27: `cst[lab[i]] = start`; `i++`; is `ptn[i - 1] > level`? -/
theorem blk_csl (s : MachineData) (LAB PT CST : BitVec 64) (i j c : Nat) (lv p : BitVec 32)
    (hi : i + 1 < 2 ^ 31) (hj : j < 2 ^ 31) (hc : c < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hr8 : s.regs.r8.toBitVec = LAB)
    (hr9 : s.regs.r9.toBitVec = PT) (hr10 : s.regs.r10.toBitVec = CST) (hr15 : s.regs.r15.toBitVec = lv.setWidth 64)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 c)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 j).toNat : Int))
    (hm : (Mem.loadInt s.dmem (CST + BitVec.ofNat 64 (4 * j)) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * j)) 4 (BitVec.ofNat 32 c).toInt)
      (PT + BitVec.ofNat 64 (4 * i)) 4 = some (p.toNat : Int)) :
    At 22 s (Post (if lv.toInt < p.toInt then 22 else 28)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 j), rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt s.dmem (CST + BitVec.ofNat 64 (4 * j)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  have ea := addr_m4' PT (i + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at ea
  sym =>
    kstep 1
    case hread => tactic => knorm [hrax, hr8]; exact kread hl
    kstep 1
    case mapped => tactic => knorm [hr10, signExtend_ofNat j hj]; exact hm
    kstep 1
    kstep 1
    case hread => tactic =>
      knorm [hr9, hrax, hrsi, hr10, signExtend_ofNat j hj, setWidth_ofNat i (by omega), succ32,
        succ32' i (by omega), setWidth_ofNat' (i + 1) (by omega), setWidth_ofNat c (by omega), ea]
      exact kread hp
    kstep 0
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr15, hrax, hrsi, hr10, sw32_64', ofInt_toNat32, signExtend_ofNat j hj, setWidth_ofNat i (by omega),
            succ32, succ32' i (by omega), setWidth_ofNat' (i + 1) (by omega), setWidth_ofNat c (by omega)]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte]
            simp
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instruction 28: back to the loop test `.Lcst`. -/
theorem blk_csback (s : MachineData) : At 28 s (Post 35 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.SgAsm
