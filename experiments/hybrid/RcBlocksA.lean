import RcMem

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem sar1 (n : Nat) (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n).sshiftRight 1 = BitVec.ofNat 64 (n / 2) := by
  rw [BitVec.sshiftRight_eq_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega

/-- The save area after the entry: `save[0] = ra` and the six callee-saved registers of `r`
    at `A + 88, ..., A + 136`. -/
def saveMem (m : DataMem) (A ra : BitVec 64) (r : Reg64s) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m
    (A + 88#64) 8 ra.toInt) (A + 96#64) 8 r.rbx.toBitVec.toInt) (A + 104#64) 8 r.rbp.toBitVec.toInt)
    (A + 112#64) 8 r.r12.toBitVec.toInt) (A + 120#64) 8 r.r13.toBitVec.toInt)
    (A + 128#64) 8 r.r14.toBitVec.toInt) (A + 136#64) 8 r.r15.toBitVec.toInt

variable [Kraken.WellFormedLayout rc]

omit [Kraken.WellFormedLayout rc] in
/-- The bits of `n < 2^64` from `k` up. -/
theorem nat_and_low (n k : Nat) (hk : k ≤ 64) (hn : n < 2 ^ 64) :
    n &&& ((2 ^ (64 - k) - 1) * 2 ^ k) = n / 2 ^ k * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h1 : k ≤ i
  · by_cases h2 : i < 64
    · simp [h1, show i - k < 64 - k by omega, Nat.sub_add_cancel h1]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, show ¬ i - k < 64 - k by omega, Nat.sub_add_cancel h1, this]
  · simp [h1]

omit [Kraken.WellFormedLayout rc] in
/-- `(n & -8) << 2`: the bytes of the 8-int blocks. -/
theorem and_shl4 (n : Nat) (hn : n < 2 ^ 62) :
    (BitVec.ofNat 64 n &&& 18446744073709551608#64) <<< 2 = BitVec.ofNat 64 (32 * (n / 8)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show 18446744073709551608 % 2 ^ 64 = (2 ^ (64 - 3) - 1) * 2 ^ 3 from rfl,
    nat_and_low n 3 (by decide) (by omega), Nat.shiftLeft_eq]
  omega

omit [Kraken.WellFormedLayout rc] in
/-- `(m & -4) << 3`: the bytes of the 4-word blocks. -/
theorem and_shl3 (n : Nat) (hn : n < 2 ^ 62) :
    (BitVec.ofNat 64 n &&& 18446744073709551612#64) <<< 3 = BitVec.ofNat 64 (32 * (n / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show 18446744073709551612 % 2 ^ 64 = (2 ^ (64 - 2) - 1) * 2 ^ 2 from rfl,
    nat_and_low n 2 (by decide) (by omega), Nat.shiftLeft_eq]
  omega

omit [Kraken.WellFormedLayout rc] in
theorem shr3 (k : Nat) (hk : k < 2 ^ 63) : (BitVec.ofNat 64 k).ushiftRight 3 = BitVec.ofNat 64 (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 k >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 20000 in
/-- Instructions 0-20: the save area, the loads, `rax = 0`, `xmm0 = 0` (`vmovq`: the whole
    register), `r8 = 32 (n / 8)` (the bytes of the 8-int blocks), `rcx = 0`; on to `.Ly1t`. -/
theorem blk_entry (s : MachineData) (A ra CNT WP BK : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (hra : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toNat : Int))
    (h88 : (Mem.loadInt s.dmem (A + 88#64) 8).isSome) (h96 : (Mem.loadInt s.dmem (A + 96#64) 8).isSome)
    (h104 : (Mem.loadInt s.dmem (A + 104#64) 8).isSome) (h112 : (Mem.loadInt s.dmem (A + 112#64) 8).isSome)
    (h120 : (Mem.loadInt s.dmem (A + 120#64) 8).isSome) (h128 : (Mem.loadInt s.dmem (A + 128#64) 8).isSome)
    (h136 : (Mem.loadInt s.dmem (A + 136#64) 8).isSome)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (CNT.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (WP.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (BK.toNat : Int)) :
    At 0 s (Post 25
      { s.regs with
          rax := .ofBitVec 0, rbx := .ofBitVec A, rcx := .ofBitVec 0, rdx := .ofBitVec BK,
          rsi := .ofBitVec WP, rdi := .ofBitVec CNT, r8 := .ofBitVec (BitVec.ofNat 64 (32 * (n / 8))),
          r15 := .ofBitVec (BitVec.ofNat 64 n) }
      { s.zmms with zmm0 := 0#512 } (saveMem s.dmem A ra s.regs) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm []; exact kread hra
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store h96 _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store h104 _ _ _) _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store (mapped_store h112 _ _ _) _ _ _) _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store (mapped_store (mapped_store h120 _ _ _) _ _ _) _ _ _) _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store (mapped_store (mapped_store (mapped_store h128 _ _ _) _ _ _) _ _ _) _ _ _) _ _ _
    kstep 1
    case mapped => tactic => knorm [hA]; exact mapped_store (mapped_store (mapped_store (mapped_store (mapped_store (mapped_store h136 _ _ _) _ _ _) _ _ _) _ _ _) _ _ _) _ _ _
    kstep 2
    case hread => tactic =>
      knorm [hA]
      simp (disch := decide) only [load_store_off']
      exact kread h80
    kstep 1
    case hread => tactic =>
      knorm [hA]
      simp (disch := decide) only [load_store_off']
      exact kread h32
    kstep 1
    case hread => tactic =>
      knorm [hA]
      simp (disch := decide) only [load_store_off']
      exact kread h64
    kstep 1
    case hread => tactic =>
      knorm [hA]
      simp (disch := decide) only [load_store_off']
      exact kread h56
    kstep 5
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 2
        tactic =>
          knorm [hA, BitVec.xor_self, BitVec.setWidth_zero, signExtend_ofNat n hn, and_shl4 n (by omega)]
          kfin

omit [Kraken.WellFormedLayout rc] in
theorem l64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb != ((a - b).toInt != x - y)) = decide (x < y) := by
  subst hx hy; exact l64 a b

omit [Kraken.WellFormedLayout rc] in
theorem toNat_small (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Kraken.WellFormedLayout rc] in
theorem ofNat_succ64 (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]

omit [Kraken.WellFormedLayout rc] in
theorem ofNat_succ64' (k : Nat) : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]; rfl

omit [Kraken.WellFormedLayout rc] in
theorem ofNat_succ32 (k : Nat) : 32#64 + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 32) := by
  rw [BitVec.add_comm, BitVec.ofNat_add]

set_option maxRecDepth 20000 in
/-- Instructions 25-27 (`.Ly1t`): `rcx < r8`? -/
theorem blk_y1t (s : MachineData) (k h : Nat) (hk : k < 2 ^ 62) (hh : h < 2 ^ 62)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 h) :
    At 25 s (Post (if k < h then 21 else 28) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, hr8]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases hc : k < h
      · simp only [hc, Int.ofNat_lt, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [hc, Int.ofNat_lt, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 21-24 (`.Ly1`): bytes `k .. k + 32` of `count` and of `workperm` zeroed, `rcx += 32`. -/
theorem blk_y1 (s : MachineData) (CNT WP : BitVec 64) (k : Nat) (hk : k + 32 < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = CNT) (hrsi : s.regs.rsi.toBitVec = WP)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hz : s.zmms.zmm0 = 0#512)
    (hm1 : (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 k) 32).isSome)
    (hm2 : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 k) 32).isSome) :
    At 21 s (Post 25 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (k + 32)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (CNT + BitVec.ofNat 64 k) 32 0)
        (WP + BitVec.ofNat 64 k) 32 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hrsi, hrcx, Nat.one_mul]; exact mapped_store hm2 _ _ _
    kstep 1
    tactic =>
      knorm [hrdi, hrsi, hrcx, hz, Nat.one_mul, ofNat_succ32]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 28-31: `rcx = k / 8` (the word the blocks reached), `r8 = n >> 1`; on to `.Lz1t`. -/
theorem blk_y1e (s : MachineData) (k n : Nat) (hk : k < 2 ^ 62) (hn : n < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n) :
    At 28 s (Post 36 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (k / 8)), r8 := .ofBitVec (BitVec.ofNat 64 (n / 2)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 2
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
          intro f2
          sym =>
            kstep 1
            tactic =>
              knorm [hrcx, hr15, shr3 k (by omega), sar1 n (by omega)]
              kfin

set_option maxRecDepth 20000 in
/-- Instructions 36-38 (`.Lz1t`): `rcx < r8`? -/
theorem blk_z1t (s : MachineData) (k h : Nat) (hk : k < 2 ^ 62) (hh : h < 2 ^ 62)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 h) :
    At 36 s (Post (if k < h then 32 else 39) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, hr8]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases hc : k < h
      · simp only [hc, Int.ofNat_lt, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [hc, Int.ofNat_lt, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 32-35 (`.Lz1`): `count` word `k` and `workperm` word `k` zeroed, `++k`. -/
theorem blk_z1 (s : MachineData) (CNT WP : BitVec 64) (k : Nat) (hk : k + 1 < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = CNT) (hrsi : s.regs.rsi.toBitVec = WP)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hrax : s.regs.rax.toBitVec = 0)
    (hm1 : (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (8 * k)) 8).isSome)
    (hm2 : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (8 * k)) 8).isSome) :
    At 32 s (Post 36 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (k + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (CNT + BitVec.ofNat 64 (8 * k)) 8 0)
        (WP + BitVec.ofNat 64 (8 * k)) 8 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdi, hrcx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hrsi, hrcx]; exact mapped_store hm2 _ _ _
    kstep 1
    tactic =>
      knorm [hrdi, hrsi, hrcx, hrax, ofNat_succ64, ofNat_succ64', toNat_small k (by omega)]
      kfin

omit [Kraken.WellFormedLayout rc] in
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

set_option maxRecDepth 20000 in
/-- Instructions 39-40: `n` odd? -/
theorem blk_odd (s : MachineData) (n : Nat) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n) :
    At 39 s (Post (if n % 2 = 0 then 43 else 41) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr15]
      rw [and1_eq0]
      by_cases h : n % 2 = 0
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

omit [Kraken.WellFormedLayout rc] in
theorem addr_last (B : BitVec 64) (n : Nat) (h1 : 1 ≤ n) (hn : n < 2 ^ 31) :
    B + BitVec.ofNat 64 (4 * n) + BitVec.ofInt 64 (Int64.toInt (-4)) = B + BitVec.ofNat 64 (4 * (n - 1)) := by
  have : BitVec.ofInt 64 (Int64.toInt (-4)) = -4#64 := by decide
  rw [this]
  bv_omega

set_option maxRecDepth 20000 in
/-- Instructions 41-42: `count[n-1] = 0`, `workperm[n-1] = 0` (`n` odd). -/
theorem blk_oddz (s : MachineData) (CNT WP : BitVec 64) (n : Nat) (h1 : 1 ≤ n) (hn : n < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = CNT) (hrsi : s.regs.rsi.toBitVec = WP)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n) (hrax : s.regs.rax.toBitVec = 0)
    (hm1 : (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (4 * (n - 1))) 4).isSome)
    (hm2 : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * (n - 1))) 4).isSome) :
    At 41 s (Post 43 s.regs s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (CNT + BitVec.ofNat 64 (4 * (n - 1))) 4 0)
        (WP + BitVec.ofNat 64 (4 * (n - 1))) 4 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr15, hrdi, addr_last _ n h1 hn]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hr15, hrsi, addr_last _ n h1 hn]; exact mapped_store hm2 _ _ _
    kstep 0
    tactic =>
      knorm [hr15, hrdi, hrsi, hrax, addr_last _ n h1 hn, BitVec.setWidth_zero, BitVec.toInt_zero]
      kfin

omit [Kraken.WellFormedLayout rc] in
theorem ofInt_one : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := by decide

set_option maxRecDepth 20000 in
/-- Instructions 43-48 (`.Lz2s`): `r8 = 32 ((n + 1) / 4)` (the bytes of the 4-word blocks), `rcx = 0`;
    on to `.Ly2t`. -/
theorem blk_z2s (s : MachineData) (n : Nat) (hn : n < 2 ^ 31)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n) :
    At 43 s (Post 52 { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (32 * ((n + 1) / 4))), rcx := .ofBitVec 0 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 2
        tactic =>
          knorm [hr15, BitVec.xor_self, BitVec.setWidth_zero, ofInt_one, ofNat_succ64, ofNat_succ64',
            and_shl3 (n + 1) (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 52-54 (`.Ly2t`): `rcx < r8`? -/
theorem blk_y2t (s : MachineData) (k h : Nat) (hk : k < 2 ^ 62) (hh : h < 2 ^ 62)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 h) :
    At 52 s (Post (if k < h then 49 else 55) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, hr8]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases hc : k < h
      · simp only [hc, Int.ofNat_lt, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [hc, Int.ofNat_lt, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 49-51 (`.Ly2`): bytes `k .. k + 32` of `bucket` zeroed, `rcx += 32`. -/
theorem blk_y2 (s : MachineData) (BK : BitVec 64) (k : Nat) (hk : k + 32 < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BK)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hz : s.zmms.zmm0 = 0#512)
    (hm : (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 k) 32).isSome) :
    At 49 s (Post 52 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (k + 32)) } s.zmms
      (Mem.storeInt s.dmem (BK + BitVec.ofNat 64 k) 32 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    tactic =>
      knorm [hrdx, hrcx, hz, Nat.one_mul, ofNat_succ32]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 55-57: `rcx = k / 8` (the word the blocks reached), `r8 = n + 1`; on to `.Lz2t`. -/
theorem blk_y2e (s : MachineData) (k n : Nat) (hk : k < 2 ^ 62) (hn : n < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n) :
    At 55 s (Post 61 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (k / 8)), r8 := .ofBitVec (BitVec.ofNat 64 (n + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 2
        tactic =>
          knorm [hrcx, hr15, shr3 k (by omega), ofInt_one, ofNat_succ64, ofNat_succ64']
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 61-63 (`.Lz2t`): `rcx < r8`? -/
theorem blk_z2t (s : MachineData) (k h : Nat) (hk : k < 2 ^ 62) (hh : h < 2 ^ 62)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 h) :
    At 61 s (Post (if k < h then 58 else 64) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, hr8]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases hc : k < h
      · simp only [hc, Int.ofNat_lt, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [hc, Int.ofNat_lt, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 58-60 (`.Lz2`): `bucket` word `k` zeroed, `++k`. -/
theorem blk_z2 (s : MachineData) (BK : BitVec 64) (k : Nat) (hk : k + 1 < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BK)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k) (hrax : s.regs.rax.toBitVec = 0)
    (hm : (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (8 * k)) 8).isSome) :
    At 58 s (Post 61 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (k + 1)) } s.zmms
      (Mem.storeInt s.dmem (BK + BitVec.ofNat 64 (8 * k)) 8 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdx, hrcx]; exact hm
    kstep 1
    tactic =>
      knorm [hrdx, hrcx, hrax, ofNat_succ64, ofNat_succ64', toNat_small k (by omega)]
      kfin

omit [Kraken.WellFormedLayout rc] in
theorem lea_posp (B : BitVec 64) (n : Nat) (hn : n < 2 ^ 31) :
    B + BitVec.ofNat 64 (4 * n) + BitVec.ofInt 64 (Int64.toInt 8) = B + BitVec.ofNat 64 (4 * (n + 2)) := by
  have : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
  rw [this]
  bv_omega

/-! ## The cell scan -/

omit [Kraken.WellFormedLayout rc] in
theorem sw32_64r (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

omit [Kraken.WellFormedLayout rc] in
theorem beq_sub64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

omit [Kraken.WellFormedLayout rc] in
theorem and_self_eq0 (a : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a &&& BitVec.ofNat 64 a == 0#64) = decide (a = 0) := by
  rw [BitVec.and_self]
  by_cases h : a = 0
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp at this; omega
    simp [h, this]

omit [Kraken.WellFormedLayout rc] in
theorem disp0 : BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * 0) := by decide
omit [Kraken.WellFormedLayout rc] in
theorem disp1 : BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 1 := by decide
omit [Kraken.WellFormedLayout rc] in
theorem disp2 : BitVec.ofInt 64 (Int64.toInt 2) = BitVec.ofNat 64 2 := by decide
omit [Kraken.WellFormedLayout rc] in
theorem disp3 : BitVec.ofInt 64 (Int64.toInt 3) = BitVec.ofNat 64 3 := by decide
omit [Kraken.WellFormedLayout rc] in
/-- `leal j(%rcx), %eax`. -/
theorem lea32 (c j : Nat) (d : Int64) (hd : BitVec.ofInt 64 d.toInt = BitVec.ofNat 64 j) (h : c + j < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c + BitVec.ofInt 64 d.toInt)) = BitVec.ofNat 64 (c + j) := by
  rw [hd]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
omit [Kraken.WellFormedLayout rc] in
theorem lea1 (c : Nat) (h : c + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c + BitVec.ofInt 64 (Int64.toInt 1))) = BitVec.ofNat 64 (c + 1) :=
  lea32 c 1 1 (by decide) h
omit [Kraken.WellFormedLayout rc] in
theorem lea2 (c : Nat) (h : c + 2 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c + BitVec.ofInt 64 (Int64.toInt 2))) = BitVec.ofNat 64 (c + 2) :=
  lea32 c 2 2 (by decide) h
omit [Kraken.WellFormedLayout rc] in
theorem lea3 (c : Nat) (h : c + 3 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c + BitVec.ofInt 64 (Int64.toInt 3))) = BitVec.ofNat 64 (c + 3) :=
  lea32 c 3 3 (by decide) h
omit [Kraken.WellFormedLayout rc] in
theorem add4 (c : Nat) : BitVec.ofNat 64 c + BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 (c + 4) := by
  have : BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 := by decide
  rw [this, BitVec.ofNat_add]

omit [Kraken.WellFormedLayout rc] in
/-- `ptn`/`posp` entry `c + j` as `4j(base, c, 4)`. -/
theorem addr_disp (B : BitVec 64) (c j : Nat) (d : Int64) (hd : BitVec.ofInt 64 d.toInt = BitVec.ofNat 64 (4 * j)) :
    B + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 d.toInt = B + BitVec.ofNat 64 (4 * (c + j)) := by
  rw [hd, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

omit [Kraken.WellFormedLayout rc] in
theorem addr4 (B : BitVec 64) (c : Nat) :
    B + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (Int64.toInt 4) = B + BitVec.ofNat 64 (4 * (c + 1)) :=
  addr_disp B c 1 4 (by decide)
omit [Kraken.WellFormedLayout rc] in
theorem addr8 (B : BitVec 64) (c : Nat) :
    B + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (Int64.toInt 8) = B + BitVec.ofNat 64 (4 * (c + 2)) :=
  addr_disp B c 2 8 (by decide)
omit [Kraken.WellFormedLayout rc] in
theorem addr12 (B : BitVec 64) (c : Nat) :
    B + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (Int64.toInt 12) = B + BitVec.ofNat 64 (4 * (c + 3)) :=
  addr_disp B c 3 12 (by decide)

omit [Kraken.WellFormedLayout rc] in
theorem toInt_n3 (n : Nat) (hn : n < 2 ^ 31) : (BitVec.ofInt 64 ((n : Int) - 3)).toInt = (n : Int) - 3 := by
  rw [BitVec.toInt_ofInt]; rw [Int.bmod_def]; split <;> omega

omit [Kraken.WellFormedLayout rc] in
theorem lea_n3 (n : Nat) : BitVec.ofNat 64 n + BitVec.ofInt 64 (Int64.toInt (-3)) = BitVec.ofInt 64 ((n : Int) - 3) := by
  have : BitVec.ofInt 64 (Int64.toInt (-3)) = BitVec.ofInt 64 (-3) := by decide
  rw [this, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]; rfl

set_option maxRecDepth 20000 in
/-- Instructions 64-71: `count[0] = n`; the cell scan's registers: `rsi = posp = bucket + 4 (n + 2)`,
    `r8 = ptn`, `r9 = level` (zero-extended), `prev = cell1 = 0`, `r11 = n - 3`. -/
theorem blk_cs0 (s : MachineData) (A CNT BK PT : BitVec 64) (lv : BitVec 32) (n : Nat) (hn : n < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hrdi : s.regs.rdi.toBitVec = CNT) (hrdx : s.regs.rdx.toBitVec = BK)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n)
    (hm : (Mem.loadInt s.dmem CNT 4).isSome)
    (h16 : Mem.loadInt (Mem.storeInt s.dmem CNT 4 (BitVec.ofNat 32 n).toInt) (A + 16#64) 8 = some (PT.toNat : Int))
    (h72 : Mem.loadInt (Mem.storeInt s.dmem CNT 4 (BitVec.ofNat 32 n).toInt) (A + 72#64) 4 = some (lv.toNat : Int)) :
    At 64 s (Post 89
      { s.regs with
          rsi := .ofBitVec (BK + BitVec.ofNat 64 (4 * (n + 2))), r8 := .ofBitVec PT,
          r9 := .ofBitVec (lv.setWidth 64), r10 := .ofBitVec 0, rcx := .ofBitVec 0,
          r11 := .ofBitVec (BitVec.ofInt 64 ((n : Int) - 3)) }
      s.zmms (Mem.storeInt s.dmem CNT 4 (BitVec.ofNat 32 n).toInt) s.df) := by
  unfold At
  sym =>
    kstep 3
    case hread => tactic => knorm [hrbx, hrdi, hr15, setWidth_ofNat n (by omega)]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hrbx, hrdi, hr15, setWidth_ofNat n (by omega)]; exact kread h72
    kstep 4
    tactic =>
      knorm [hrbx, hrdi, hrdx, hr15, setWidth_ofNat n (by omega), lea_posp BK n hn, BitVec.xor_self,
        BitVec.setWidth_zero, ofInt_toNat32, lea_n3]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 89-91 (`.Lct`): `cell1 < n - 3`? -/
theorem blk_ct (s : MachineData) (c n : Nat) (hc : c < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr11 : s.regs.r11.toBitVec = BitVec.ofInt 64 ((n : Int) - 3)) :
    At 89 s (Post (if c + 3 < n then 72 else 92) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, hr11]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_n3 n hn]
      by_cases h : c + 3 < n
      · simp only [h, show (c : Int) < (n : Int) - 3 by omega, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show ¬ (c : Int) < (n : Int) - 3 by omega, decide_false, ↓reduceIte, Kraken.Effects.All,
          Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 92-93: `cell1 ≥ n` goes to `.Lcdone` (123). -/
theorem blk_ct2 (s : MachineData) (c n : Nat) (hc : c < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n) :
    At 92 s (Post (if n ≤ c then 123 else 94) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, hr15]
      rw [ge64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : n ≤ c
      · simp only [h, Int.ofNat_le, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, Int.ofNat_le, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 72-74 (`.Lc4`): `ptn[cell1] > level` goes to `.Lcnon` (108). -/
theorem blk_t0 (s : MachineData) (PT : BitVec 64) (lv p : BitVec 32) (c : Nat) (hc : c < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = PT) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr9 : s.regs.r9.toBitVec = lv.setWidth 64)
    (hp : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * c)) 4 = some (p.toNat : Int)) :
    At 72 s (Post (if lv.toInt < p.toInt then 108 else 75) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrcx]; exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr8, hrcx, hr9, ofInt_toNat32, sw32_64r]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 94-96 (`.Lc`): `ptn[cell1] > level` goes to `.Lcnon` (108). -/
theorem blk_l (s : MachineData) (PT : BitVec 64) (lv p : BitVec 32) (c : Nat) (hc : c < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = PT) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr9 : s.regs.r9.toBitVec = lv.setWidth 64)
    (hp : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * c)) 4 = some (p.toNat : Int)) :
    At 94 s (Post (if lv.toInt < p.toInt then 108 else 97) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hrcx]; exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr8, hrcx, hr9, ofInt_toNat32, sw32_64r]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 75-78: `posp[cell1] = cell1`, `eax = cell1 + 1`; `ptn[cell1 + 1] > level` goes to
    `R18` (106). -/
theorem blk_w0 (s : MachineData) (PP PT : BitVec 64) (lv p : BitVec 32) (c : Nat) (hc : c + 4 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PP) (hr8 : s.regs.r8.toBitVec = PT)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hr9 : s.regs.r9.toBitVec = lv.setWidth 64)
    (hm : (Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4 (BitVec.ofNat 32 c).toInt)
      (PT + BitVec.ofNat 64 (4 * (c + 1))) 4 = some (p.toNat : Int)) :
    At 75 s (Post (if lv.toInt < p.toInt then 106 else 79)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c + 1)) } s.zmms
      (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hrcx]; exact hm
    kstep 2
    case hread => tactic =>
      knorm [hrsi, hrcx, hr8, setWidth_ofNat c (by omega), addr4]
      exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, hr8, hrcx, hr9, ofInt_toNat32, sw32_64r, setWidth_ofNat c (by omega), lea1 c (by omega)]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 79-82: `posp[cell1 + 1] = cell1 + 1`, `eax = cell1 + 2`; `ptn[cell1 + 2] > level`
    goes to `R19` (104). -/
theorem blk_w1 (s : MachineData) (PP PT : BitVec 64) (lv p : BitVec 32) (c : Nat) (hc : c + 4 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PP) (hr8 : s.regs.r8.toBitVec = PT)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hr9 : s.regs.r9.toBitVec = lv.setWidth 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (c + 1))
    (hm : (Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * (c + 1))) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * (c + 1))) 4 (BitVec.ofNat 32 (c + 1)).toInt)
      (PT + BitVec.ofNat 64 (4 * (c + 2))) 4 = some (p.toNat : Int)) :
    At 79 s (Post (if lv.toInt < p.toInt then 104 else 83)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c + 2)) } s.zmms
      (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * (c + 1))) 4 (BitVec.ofNat 32 (c + 1)).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hrcx, addr4]; exact hm
    kstep 2
    case hread => tactic =>
      knorm [hrsi, hrcx, hr8, hrax, setWidth_ofNat (c + 1) (by omega), addr4, addr8]
      exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, hr8, hrcx, hr9, hrax, ofInt_toNat32, sw32_64r, setWidth_ofNat (c + 1) (by omega), addr4,
            lea2 c (by omega)]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 83-86: `posp[cell1 + 2] = cell1 + 2`, `eax = cell1 + 3`; `ptn[cell1 + 3] > level`
    goes to `R20` (102). -/
theorem blk_w2 (s : MachineData) (PP PT : BitVec 64) (lv p : BitVec 32) (c : Nat) (hc : c + 4 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PP) (hr8 : s.regs.r8.toBitVec = PT)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hr9 : s.regs.r9.toBitVec = lv.setWidth 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (c + 2))
    (hm : (Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * (c + 2))) 4).isSome)
    (hp : Mem.loadInt (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * (c + 2))) 4 (BitVec.ofNat 32 (c + 2)).toInt)
      (PT + BitVec.ofNat 64 (4 * (c + 3))) 4 = some (p.toNat : Int)) :
    At 83 s (Post (if lv.toInt < p.toInt then 102 else 87)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c + 3)) } s.zmms
      (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * (c + 2))) 4 (BitVec.ofNat 32 (c + 2)).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hrcx, addr8]; exact hm
    kstep 2
    case hread => tactic =>
      knorm [hrsi, hrcx, hr8, hrax, setWidth_ofNat (c + 2) (by omega), addr8, addr12]
      exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, hr8, hrcx, hr9, hrax, ofInt_toNat32, sw32_64r, setWidth_ofNat (c + 2) (by omega), addr8,
            lea3 c (by omega)]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 87-88: `posp[cell1 + 3] = cell1 + 3`, `cell1 += 4`; on to `.Lct` (89). -/
theorem blk_w3 (s : MachineData) (PP : BitVec 64) (c : Nat) (hc : c + 4 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PP) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (c + 3))
    (hm : (Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * (c + 3))) 4).isSome) :
    At 87 s (Post 89 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c + 4)) } s.zmms
      (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * (c + 3))) 4 (BitVec.ofNat 32 (c + 3)).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hrcx, addr12]; exact hm
    kstep 1
    tactic =>
      knorm [hrsi, hrcx, hrax, setWidth_ofNat (c + 3) (by omega), addr12, add4]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 102-103: `++cell1`. -/
theorem blk_i3 (s : MachineData) (c : Nat) (hc : c + 1 < 2 ^ 63)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) :
    At 102 s (Post 104 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, ofNat_succ64, ofNat_succ64']
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 104-105: `++cell1`. -/
theorem blk_i2 (s : MachineData) (c : Nat) (hc : c + 1 < 2 ^ 63)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) :
    At 104 s (Post 106 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, ofNat_succ64, ofNat_succ64']
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 106-107: `++cell1`. -/
theorem blk_i1 (s : MachineData) (c : Nat) (hc : c + 1 < 2 ^ 63)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) :
    At 106 s (Post 108 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, ofNat_succ64, ofNat_succ64']
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 97-100: `posp[cell1] = cell1`, `++cell1`; `cell1 < n` goes back to `.Lc` (94). -/
theorem blk_l2 (s : MachineData) (PP : BitVec 64) (c n : Nat) (hc : c + 1 < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PP) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n)
    (hm : (Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4).isSome) :
    At 97 s (Post (if c + 1 < n then 94 else 101) { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c + 1)) } s.zmms
      (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * c)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hrcx]; exact hm
    kstep 3
    tactic =>
      knorm [hrsi, hrcx, hr15, setWidth_ofNat c (by omega), ofNat_succ64, ofNat_succ64', toNat_small c (by omega)]
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : c + 1 < n
      · simp only [h, Int.ofNat_lt, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, Int.ofNat_lt, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instruction 101: to `.Lcdone` (123). -/
theorem blk_lj (s : MachineData) :
    At 101 s (Post 123 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 108-109 (`.Lcnon`): `cell2 = cell1`. -/
theorem blk_n0 (s : MachineData) :
    At 108 s (Post 110 { s.regs with rax := s.regs.rcx } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 110-113 (`.Lc2`): `++cell2`; `ptn[cell2] > level` goes back to `.Lc2`. -/
theorem blk_n2 (s : MachineData) (PT : BitVec 64) (lv p : BitVec 32) (c2 : Nat) (hc : c2 + 1 < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = PT) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c2)
    (hr9 : s.regs.r9.toBitVec = lv.setWidth 64)
    (hp : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * (c2 + 1))) 4 = some (p.toNat : Int)) :
    At 110 s (Post (if lv.toInt < p.toInt then 110 else 114)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c2 + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    case hread => tactic => knorm [hr8, hrax, ofNat_succ64, ofNat_succ64', toNat_small c2 (by omega)]; exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr8, hrax, hr9, ofInt_toNat32, sw32_64r, ofNat_succ64, ofNat_succ64', toNat_small c2 (by omega)]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < p.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 114-116: `posp[cell1] = cell2`; `cell1 = 0` goes to `.Lcn` (120). -/
theorem blk_n3 (s : MachineData) (PP : BitVec 64) (c1 c2 : Nat) (h1 : c1 < 2 ^ 31) (h2 : c2 < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = PP) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c1)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c2)
    (hm : (Mem.loadInt s.dmem (PP + BitVec.ofNat 64 (4 * c1)) 4).isSome) :
    At 114 s (Post (if c1 = 0 then 120 else 117) s.regs s.zmms
      (Mem.storeInt s.dmem (PP + BitVec.ofNat 64 (4 * c1)) 4 (BitVec.ofNat 32 c2).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hrcx]; exact hm
    kstep 2
    tactic =>
      knorm [hrsi, hrcx, hrax, setWidth_ofNat c2 (by omega)]
      rw [and_self_eq0 c1 (by omega)]
      by_cases h : c1 = 0
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 117-119: a nonsingleton cell after cell 0: `count[cell1] = n`,
    `count[prev] = cell1`, `prev = cell1`. -/
theorem blk_c5 (s : MachineData) (CNT : BitVec 64) (c1 pv n : Nat) (h1 : c1 < 2 ^ 31) (hpv : pv < 2 ^ 31)
    (hn : n < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = CNT) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c1)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 pv) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n)
    (hm1 : (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (4 * c1)) 4).isSome)
    (hm2 : (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (4 * pv)) 4).isSome) :
    At 117 s (Post 120 { s.regs with r10 := .ofBitVec (BitVec.ofNat 64 c1) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (CNT + BitVec.ofNat 64 (4 * c1)) 4 (BitVec.ofNat 32 n).toInt)
        (CNT + BitVec.ofNat 64 (4 * pv)) 4 (BitVec.ofNat 32 c1).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdi, hrcx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hrdi, hr10]; exact mapped_store hm2 _ _ _
    kstep 1
    tactic =>
      knorm [hrdi, hrcx, hr10, hr15, setWidth_ofNat c1 (by omega), setWidth_ofNat n (by omega)]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 120-122 (`.Lcn`): `cell1 = cell2 + 1`; back to `.Lct` (89). -/
theorem blk_cn (s : MachineData) (c2 : Nat) (h2 : c2 + 1 < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c2) :
    At 120 s (Post 89 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (c2 + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, ofInt_one, ofNat_succ64, ofNat_succ64']
      kfin

end NautyVerified.Hybrid.RcAsm
