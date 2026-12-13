import BsStep

/-!
# Blocks of `bestcell_sg_core`: entry and the scan

Each lemma runs one straight-line block (up to its branch) and states the exact machine
data it ends in. Instruction numbers are positions in `bsProgram` (labels count).
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem sw32_64' (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem l64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb != ((a - b).toInt != x - y)) = decide (x < y) := by
  subst hx hy; exact l64 a b

theorem sw_ofNat (i : Nat) : (BitVec.ofNat 64 i).setWidth 32 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

theorem beq0_64 (t : Nat) (ht : t < 2 ^ 64) : (BitVec.ofNat 64 t == 0#64) = decide (t = 0) := by
  by_cases h : t = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 t ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp at this; omega
    simp [h, this]

theorem half4 (n : Nat) (hn : n < 2 ^ 31) :
    BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)))).ushiftRight 1) *
      4#64 = BitVec.ofNat 64 (4 * (n / 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  have : n % 2 ^ 64 % 2 ^ 32 = n := by omega
  rw [this, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (by omega : n / 2 ^ 1 < 2 ^ 64)]
  omega

variable [Kraken.WellFormedLayout bs]

set_option maxRecDepth 20000 in
/-- Instructions 1-20: park the callee-saved registers and the struct pointer, load `ptn`,
    `lab`, `START`, `NNTCELL`, `level`, `n`; `SIZE = START + n/2`, `i = nnt = 0`; `0 < n`. -/
theorem blk_entry (s : MachineData) (A pt lb w1 w2 : BitVec 64) (lv : BitVec 32) (n : Nat)
    (hn : n < 2 ^ 31) (hn0 : 0 < n) (hA : s.regs.rdi.toBitVec = A)
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (pt.toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (lb.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (w1.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (w2.toNat : Int))
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some (lv.toNat : Int))
    (h84 : Mem.loadInt s.dmem (A + 84#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 0 s (Post 21
      { s.regs with
          rax := .ofBitVec 0, rcx := .ofBitVec (BitVec.ofNat 64 n), rsi := .ofBitVec (lv.setWidth 64),
          rbp := .ofBitVec lb, r8 := .ofBitVec w2, r9 := .ofBitVec pt, r10 := .ofBitVec w1,
          r11 := .ofBitVec (w1 + BitVec.ofNat 64 (4 * (n / 2))), r12 := .ofBitVec 0 }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.rbp.toBitVec,
          zmm2 := vx s.regs.r12.toBitVec, zmm3 := vx s.regs.r13.toBitVec,
          zmm4 := vx s.regs.r14.toBitVec, zmm5 := vx s.regs.r15.toBitVec,
          zmm6 := vx A }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 8
    case hread => tactic => knorm [hA]; exact kread h32
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h24
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h48
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h80
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h84
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 5
        tactic =>
          knorm [hA, ofInt_toNat, ofInt_toNat32, signExtend_ofNat n hn, BitVec.xor_self, BitVec.setWidth_zero,
            half4 n hn]
          rw [ge64, toInt_ofNat64 n (by omega)]
          simp only [show decide ((n : Int) ≤ (0#64).toInt) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
            Kraken.Effects.All]
          kfin

/-- Instructions 22-23 (and 29-30): `ptn[i] > level`? -/
theorem blk_scan (K F : Nat) (hK : (K = 21 ∧ F = 24) ∨ (K = 29 ∧ F = 31))
    (s : MachineData) (PT : BitVec 64) (lv x : BitVec 32) (i : Nat)
    (hr9 : s.regs.r9.toBitVec = PT) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * i)) 4 = some (x.toNat : Int)) :
    At K s (Post (if lv.toInt < x.toInt then 37 else F) s.regs s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrax]; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, ofInt_toNat32, sw32_64']
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 24-28 (and 31-35): `NNTCELL[lab[i]] = n`, `++i`; on if `i < n`. -/
theorem blk_sing (K T F : Nat) (hK : (K = 24 ∧ T = 29 ∧ F = 58) ∨ (K = 31 ∧ T = 21 ∧ F = 36))
    (s : MachineData) (LB NC : BitVec 64) (i n v : Nat) (hv : v < 2 ^ 31) (hi : i + 1 < 2 ^ 62)
    (hn : n < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = LB) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr8 : s.regs.r8.toBitVec = NC) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n)
    (hld : Mem.loadInt s.dmem (LB + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hm : (Mem.loadInt s.dmem (NC + BitVec.ofNat 64 (4 * v)) 4).isSome) :
    At K s (Post (if i + 1 < n then T else F)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 v), rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt s.dmem (NC + BitVec.ofNat 64 (4 * v)) 4 (BitVec.ofNat 32 n).toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  have hc : ((n : Int) ≤ ((i + 1 : Nat) : Int)) ↔ ¬ (i + 1 < n) := by omega
  have hc' : (((i + 1 : Nat) : Int) < (n : Int)) ↔ (i + 1 < n) := by omega
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbp, hrax]; exact kread hld
    kstep 1
    case mapped => tactic => knorm [hr8, ofInt_toNat32, signExtend_ofNat v hv]; exact hm
    kstep 3
    tactic =>
      knorm [hr8, hrcx, hrax, e, e', ofInt_toNat32, signExtend_ofNat v hv, sw_ofNat]
      first | rw [l64' _ _ _ _ rfl rfl] | rw [ge64]
      rw [toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i + 1 < n
      · simp only [h, hc, hc', decide_true, decide_false, not_true, ↓reduceIte, Kraken.Effects.All, Bool.not_true,
          Bool.false_eq_true]
        kfin
      · simp only [h, hc, hc', decide_false, decide_true, not_false_eq_true, ↓reduceIte, Kraken.Effects.All,
          Bool.false_eq_true, Bool.not_false]
        kfin

/-- A `jmp`: instruction 36 (`.Lscanned`), 107 (`.Lstk0`), 137 (`.Lflush`), 146 and 155 (back
    into the neighbour loop), 182 (`.Lcl`). -/
theorem blk_jmp (K T : Nat) (hK : (K = 36 ∧ T = 58) ∨ (K = 107 ∧ T = 159) ∨ (K = 137 ∧ T = 156) ∨
      (K = 182 ∧ T = 79))
    (s : MachineData) : At K s (Post T s.regs s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    tactic => kfin

set_option maxRecDepth 20000 in
/-- Instructions 38-39: `START[nnt] = i`, `rbx = i`. -/
theorem blk_cell (s : MachineData) (ST : BitVec 64) (i t : Nat)
    (hr10 : s.regs.r10.toBitVec = ST) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 t)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hm : (Mem.loadInt s.dmem (ST + BitVec.ofNat 64 (4 * t)) 4).isSome) :
    At 37 s (Post 40 { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 i) } s.zmms
      (Mem.storeInt s.dmem (ST + BitVec.ofNat 64 (4 * t)) 4 (BitVec.ofNat 32 i).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hr12]; exact hm
    kstep 1
    tactic =>
      knorm [hr10, hr12, hrax, sw_ofNat]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 41-45 (and 46-50): `NNTCELL[lab[j]] = nnt`, `++j`; on while `ptn[j - 1] > level`. -/
theorem blk_fill (K T : Nat) (hK : (K = 40 ∧ T = 46) ∨ (K = 46 ∧ T = 40))
    (s : MachineData) (LB NC PT : BitVec 64) (lv x : BitVec 32) (j t v : Nat) (hv : v < 2 ^ 31)
    (hj : j + 1 < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = LB) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j)
    (hr8 : s.regs.r8.toBitVec = NC) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 t)
    (hr9 : s.regs.r9.toBitVec = PT) (hrsi : s.regs.rsi.toBitVec = lv.setWidth 64)
    (hld : Mem.loadInt s.dmem (LB + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hm : (Mem.loadInt s.dmem (NC + BitVec.ofNat 64 (4 * v)) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (NC + BitVec.ofNat 64 (4 * v)) 4 (BitVec.ofNat 32 t).toInt)
      (PT + BitVec.ofNat 64 (4 * j)) 4 = some (x.toNat : Int)) :
    At K s (Post (if lv.toInt < x.toInt then T else 51)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 v), rax := .ofBitVec (BitVec.ofNat 64 (j + 1)) } s.zmms
      (Mem.storeInt s.dmem (NC + BitVec.ofNat 64 (4 * v)) 4 (BitVec.ofNat 32 t).toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]; rfl
  have ea : PT + BitVec.ofNat 64 (4 * (j + 1)) + BitVec.ofInt 64 (-4 : Int64).toInt = PT + BitVec.ofNat 64 (4 * j) := by
    rw [show BitVec.ofInt 64 (-4 : Int64).toInt = -4#64 by decide, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_assoc]
    congr 1
    rw [show BitVec.ofNat 64 (4 * 1) + -4#64 = 0#64 by decide, BitVec.add_zero]
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbp, hrax]; exact kread hld
    kstep 1
    case mapped => tactic => knorm [hr8, ofInt_toNat32, signExtend_ofNat v hv]; exact hm
    kstep 2
    case hread => tactic =>
      knorm [hr8, hr12, hrax, hr9, e, e', ofInt_toNat32, signExtend_ofNat v hv, sw_ofNat, ea]
      exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr8, hr12, hrax, hrsi, e, e', ofInt_toNat32, signExtend_ofNat v hv, sw_ofNat, sw32_64']
          first | rw [g32' _ _ _ _ rfl rfl] | rw [le32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, show ¬ x.toInt ≤ lv.toInt by omega,
              decide_false, Bool.false_eq_true]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true,
              show x.toInt ≤ lv.toInt by omega, decide_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 52-57: `SIZE[nnt] = j - i`, `++nnt`; on if `j < n`. -/
theorem blk_filled (s : MachineData) (SZ : BitVec 64) (i j t n : Nat) (hj : j < 2 ^ 31) (hij : i ≤ j)
    (ht : t + 1 < 2 ^ 62) (hn : n < 2 ^ 31)
    (hr11 : s.regs.r11.toBitVec = SZ) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 t)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n)
    (hm : (Mem.loadInt s.dmem (SZ + BitVec.ofNat 64 (4 * t)) 4).isSome) :
    At 51 s (Post (if j < n then 21 else 58)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (j - i)), r12 := .ofBitVec (BitVec.ofNat 64 (t + 1)) } s.zmms
      (Mem.storeInt s.dmem (SZ + BitVec.ofNat 64 (4 * t)) 4 (BitVec.ofNat 32 (j - i)).toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by rw [BitVec.ofNat_add]; rfl
  have es : BitVec.ofNat 32 j - BitVec.ofNat 32 i = BitVec.ofNat 32 (j - i) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have es' : (BitVec.ofNat 32 (j - i)).setWidth 64 = BitVec.ofNat 64 (j - i) := setWidth_ofNat' _ (by omega)
  have hc' : ((j : Int) < (n : Int)) ↔ (j < n) := by omega
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hrbx, sw_ofNat, sw32_64', es]
      sym =>
        kstep 1
        case mapped => tactic => knorm [hr11, hr12]; exact hm
        kstep 3
        tactic =>
          knorm [hr11, hr12, hrax, hrcx, e, e', sw_ofNat, sw32_64', es, es']
          rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
          by_cases h : j < n
          · simp only [h, hc', decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, hc', decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 59-60: no nonsingleton cell if `nnt = 0`. -/
theorem blk_scanned (s : MachineData) (t : Nat) (ht : t < 2 ^ 64)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 t) :
    At 58 s (Post (if t = 0 then 61 else 63) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr12, BitVec.and_self, beq0_64 t ht]
      by_cases h : t = 0
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 61-62: return `n`. -/
theorem blk_retn (s : MachineData) : At 61 s (Post 186 { s.regs with rax := s.regs.rcx } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instructions 64-66: `HITS`, `COUNT`, `i = 0`. -/
theorem blk_cells (s : MachineData) (A HT CT : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (HT.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (CT.toNat : Int)) :
    At 63 s (Post 67 { s.regs with r9 := .ofBitVec HT, rdx := .ofBitVec CT, rax := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h64
    kstep 1
    tactic =>
      knorm [ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 68-72: `COUNT[i] = HITS[i] = 0`, `++i`; on while `i < nnt`. -/
theorem blk_zero (s : MachineData) (HT CT : BitVec 64) (i t : Nat) (hi : i + 1 < 2 ^ 62) (ht : t < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = CT) (hr9 : s.regs.r9.toBitVec = HT)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 t)
    (hm1 : (Mem.loadInt s.dmem (CT + BitVec.ofNat 64 (4 * i)) 4).isSome)
    (hm2 : (Mem.loadInt (Mem.storeInt s.dmem (CT + BitVec.ofNat 64 (4 * i)) 4 (0#32).toInt)
      (HT + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 67 s (Post (if i + 1 < t then 67 else 73) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (CT + BitVec.ofNat 64 (4 * i)) 4 (0#32).toInt)
        (HT + BitVec.ofNat 64 (4 * i)) 4 (0#32).toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  have hc' : (((i + 1 : Nat) : Int) < (t : Int)) ↔ (i + 1 < t) := by omega
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdx, hrax]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hrdx, hrax, hr9]; exact hm2
    kstep 3
    tactic =>
      knorm [hrdx, hr9, hrax, hr12, e, e']
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i + 1 < t
      · simp only [h, hc', decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, hc', decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 73-78: `stack = HITS + n/2`, `i = 0`, `maxcnt = -1`, `j = 0`. -/
theorem blk_clinit (s : MachineData) (HT : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = HT) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) :
    At 73 s (Post 79
      { s.regs with
          r10 := .ofBitVec (HT + BitVec.ofNat 64 (4 * (n / 2))), r13 := .ofBitVec 0,
          r14 := .ofBitVec (BitVec.ofInt 64 (-1)), r15 := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 4
        tactic =>
          knorm [hr9, hrcx, BitVec.xor_self, BitVec.setWidth_zero, half4 n hn]
          kfin

end NautyVerified.Hybrid.BsAsm
