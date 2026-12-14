import SgBlocksE

/-!
# Blocks of `refine_sg_pure`: Knuth's shellsort of `hcl`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem magic3 (x : Nat) (h : x < 2 ^ 32) : x * 2863311531 / 8589934592 = x / 3 := by
  apply Nat.div_eq_of_lt_le
  · have := Nat.div_add_mod x 3
    have := Nat.mod_lt x (show 3 > 0 by decide)
    generalize x / 3 = q at *
    generalize x % 3 = r at *
    subst x
    have e : (3 * q + r) * 2863311531 = q * 8589934592 + (q + r * 2863311531) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q]; omega
    rw [e]; omega
  · have := Nat.div_add_mod x 3
    have := Nat.mod_lt x (show 3 > 0 by decide)
    generalize x / 3 = q at *
    generalize x % 3 = r at *
    subst x
    have e : (3 * q + r) * 2863311531 = q * 8589934592 + (q + r * 2863311531) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q]; omega
    rw [e, Nat.add_mul, Nat.one_mul]
    omega

theorem magic3bv (x : Nat) (h : x < 2 ^ 32) :
    (BitVec.ofNat 64 (2863311531 * (BitVec.ofNat 64 x).toNat)).ushiftRight 33 = BitVec.ofNat 64 (x / 3) := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 (2863311531 * (BitVec.ofNat 64 x).toNat)) >>> 33).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2863311531 * x < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x / 3 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow, Nat.mul_comm,
    show (2 : Nat) ^ 33 = 8589934592 from rfl, magic3 x h]

theorem g64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    (!((a - b) == 0#64) && ((a - b).msb == ((a - b).toInt != x - y))) = decide (y < x) := by
  subst hx hy
  rw [ge64 a b, sub_beq0]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.eq_of_toInt_eq e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

theorem dle_nat (a b : Nat) : decide ((a : Int) ≤ b) = decide (a ≤ b) := by simp only [decide_eq_decide]; omega
theorem dlt_nat (a b : Nat) : decide ((a : Int) < b) = decide (a < b) := by simp only [decide_eq_decide]; omega

theorem lea_3 (h c : Nat) (hc : c < 2 ^ 63) :
    BitVec.ofNat 64 h + BitVec.ofNat 64 (2 * h) + BitVec.ofInt 64 (Int64.toInt (Int64.ofNat c)) =
      BitVec.ofNat 64 (3 * h + c) := by
  have : Int64.toInt (Int64.ofNat c) = c := by
    rw [Int64.toInt_ofNat_of_lt (by omega)]
  rw [this, BitVec.ofInt_natCast, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1; omega

theorem sub32 (j h : Nat) (hjh : h ≤ j) (hj : j < 2 ^ 32) :
    BitVec.ofNat 32 j - BitVec.ofNat 32 h = BitVec.ofNat 32 (j - h) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem mul4 (X : BitVec 64) (k : Nat) : X + BitVec.ofNat 64 k * 4#64 = X + BitVec.ofNat 64 (4 * k) := by
  rw [Nat.mul_comm, BitVec.ofNat_mul]

variable [Kraken.WellFormedLayout sg]

/-- Instructions 203-204: `hitcells <= 1`? -/
theorem blk_srt0 (s : MachineData) (len : Nat) (hl : len < 2 ^ 31) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 len) :
    At 202 s (Post (if len ≤ 1 then 245 else 205) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbp, setWidth_ofNat len (by omega)]
          rw [le32' _ _ _ _ rfl (show (1#32).toInt = 1 from rfl), toInt_ofNat32 len hl,
            show decide ((len : Int) ≤ 1) = decide (len ≤ 1) from by simp only [decide_eq_decide]; omega]
          by_cases h : len ≤ 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 205-206: `hitcells >= 8`? (to `.Lbm`, else to `.Lshell`) -/
theorem blk_srt8 (s : MachineData) (len : Nat) (hl : len < 2 ^ 31) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 len) :
    At 205 s (Post (if 8 ≤ len then 933 else 207) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbp, setWidth_ofNat len (by omega)]
          rw [ge32' _ (8#32) _ 8 rfl (by decide), toInt_ofNat32 len hl,
            show decide ((8 : Int) ≤ len) = decide (8 ≤ len) from by simp only [decide_eq_decide]; omega]
          by_cases h : 8 ≤ len
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `.Lshell` (207), instruction 208: `h = 1`. -/
theorem blk_srt1 (s : MachineData) :
    At 207 s (Post 209 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 1) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 210-212: `3 * h + 3 > len`? -/
theorem blk_hup (s : MachineData) (h len : Nat) (hh : h < 2 ^ 31) (hl : len < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 h) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 len) :
    At 209 s (Post (if len < 3 * h + 3 then 215 else 213) { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (3 * h + 3)) }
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
          knorm [hrax, hrbp]
          rw [show (3 : Int64) = Int64.ofNat 3 from rfl, lea_3 h 3 (by decide),
            g64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega), dlt_nat]
          by_cases h : len < 3 * h + 3
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 213-214: `h = 3 * h + 1`. -/
theorem blk_hup2 (s : MachineData) (h : Nat) (hh : 3 * h + 1 < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 h) :
    At 213 s (Post 209 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (3 * h + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax]
      rw [show (1 : Int64) = Int64.ofNat 1 from rfl, lea_3 h 1 (by decide), setWidth_ofNat (3 * h + 1) (by omega),
        setWidth_ofNat' (3 * h + 1) (by omega)]
      kfin

/-- Instructions 216-218: `i = h`; `i >= len`? -/
theorem blk_hpass (s : MachineData) (h len : Nat) (hh : h < 2 ^ 31) (hl : len < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 h) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 len) :
    At 215 s (Post (if len ≤ h then 237 else 219) { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 h) }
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
          knorm [hrax, hrbp, setWidth_ofNat h (by omega), setWidth_ofNat' h (by omega),
            setWidth_ofNat len (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 h hh, toInt_ofNat32 len hl, dle_nat]
          by_cases h : len ≤ h
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 220-223: `v = x[i]`, `j = i`, `j - h`. -/
theorem blk_si (s : MachineData) (X : BitVec 64) (i h : Nat) (v : BitVec 32) (hhi : h ≤ i) (hi : i < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 h)
    (hr12 : s.regs.r12.toBitVec = X)
    (hv : Mem.loadInt s.dmem (X + BitVec.ofNat 64 (4 * i)) 4 = some (v.toNat : Int)) :
    At 219 s (Post 224 { s.regs with
        rsi := .ofBitVec (v.setWidth 64), rdx := .ofBitVec (BitVec.ofNat 64 i),
        rbx := .ofBitVec (BitVec.ofNat 64 (i - h)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrcx, hr12]; exact kread hv
    kstep 3
    tactic =>
      knorm [hrcx, hrax, hr12, ofInt_toNat, sw32_64', setWidth_ofNat i (by omega), setWidth_ofNat' i (by omega),
        setWidth_ofNat h (by omega), sub32 i h hhi (by omega), setWidth_ofNat' (i - h) (by omega)]
      kfin

/-- Instructions 225-227: `w = x[j - h]`; `w <= v`? -/
theorem blk_sj (s : MachineData) (X : BitVec 64) (jh : Nat) (v w : BitVec 32) (hjh : jh < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 jh)
    (hr12 : s.regs.r12.toBitVec = X) (hrsi : s.regs.rsi.toBitVec = v.setWidth 64)
    (hw : Mem.loadInt s.dmem (X + BitVec.ofNat 64 (4 * jh)) 4 = some (w.toNat : Int)) :
    At 224 s (Post (if w.toInt ≤ v.toInt then 232 else 228) { s.regs with r13 := .ofBitVec (w.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic =>
      knorm [hrbx, hr12, setWidth_ofNat jh (by omega), setWidth_ofNat' jh (by omega), mul4]
      exact kread hw
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrbx, hr12, hrsi, sw32_64', ofInt_toNat]
          rw [le32' _ _ _ _ rfl rfl]
          by_cases h : w.toInt ≤ v.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 229-232: `x[j] = w`, `j -= h`, and `j >= h`? The 32-bit `j - h` does not
overflow as both are below `2 ^ 31`, so `jge` is the signed comparison of `j` and `h`. -/
theorem blk_sjmove (s : MachineData) (X : BitVec 64) (j jh h : Nat) (w : BitVec 32) (hj : j < 2 ^ 31)
    (hjh : jh < 2 ^ 31) (hh : h < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 jh)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 h)
    (hr12 : s.regs.r12.toBitVec = X) (hr13 : s.regs.r13.toBitVec = w.setWidth 64)
    (hm : (Mem.loadInt s.dmem (X + BitVec.ofNat 64 (4 * j)) 4).isSome) :
    At 228 s (Post (if jh < h then 232 else 224) { s.regs with
        rdx := .ofBitVec (BitVec.ofNat 64 jh),
        rbx := .ofBitVec ((BitVec.ofNat 32 jh - BitVec.ofNat 32 h).setWidth 64) } s.zmms
      (Mem.storeInt s.dmem (X + BitVec.ofNat 64 (4 * j)) 4 w.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdx, hr12]; exact hm
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, hrbx, hrax, hr12, hr13, sw32_64', setWidth_ofNat jh (by omega), setWidth_ofNat' jh (by omega),
            setWidth_ofNat h (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 jh hjh, toInt_ofNat32 h hh, dle_nat]
          by_cases hc : jh < h
          · simp only [show ¬ h ≤ jh by omega, hc, decide_false, decide_true, ↓reduceIte, Kraken.Effects.All,
              Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [show h ≤ jh by omega, hc, decide_false, decide_true, ↓reduceIte, Kraken.Effects.All,
              Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 234-237: `x[j] = v`, `++i`, `i < len`? -/
theorem blk_sjend (s : MachineData) (X : BitVec 64) (j i len : Nat) (v : BitVec 32) (hj : j < 2 ^ 31)
    (hi : i + 1 < 2 ^ 31) (hl : len < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 len)
    (hr12 : s.regs.r12.toBitVec = X) (hrsi : s.regs.rsi.toBitVec = v.setWidth 64)
    (hm : (Mem.loadInt s.dmem (X + BitVec.ofNat 64 (4 * j)) 4).isSome) :
    At 232 s (Post (if i + 1 < len then 219 else 237) { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms
      (Mem.storeInt s.dmem (X + BitVec.ofNat 64 (4 * j)) 4 v.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdx, hr12]; exact hm
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, hrcx, hrbp, hr12, hrsi, sw32_64', rdx_ntz i (by omega), setWidth_ofNat len (by omega),
            setWidth_ofNat i (by omega), succ32, setWidth_ofNat (i + 1) (by omega)]
          rw [l32' _ _ _ _ rfl rfl, toInt_ofNat32 (i + 1) hi, toInt_ofNat32 len hl, dlt_nat]
          by_cases h : i + 1 < len
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 238-239: `h == 1`? -/
theorem blk_hdown (s : MachineData) (h : Nat) (hh : h < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 h) :
    At 237 s (Post (if h = 1 then 245 else 240) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, setWidth_ofNat h (by omega)]
          rw [beq_ofNat32_sub h 1 (by omega) (by decide)]
          by_cases h : h = 1
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem blk_hd_a (s : MachineData) (h : Nat) (h1 : 1 ≤ h) (hh : h < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 h) :
    At 240 s (Post 242 { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 (h - 1)), rcx := .ofBitVec (BitVec.ofNat 64 2863311531) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, setWidth_ofNat h (by omega), pred32 h h1 (by omega), setWidth_ofNat' (h - 1) (by omega)]
      kfin

theorem blk_hd_b (s : MachineData) (x : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 2863311531) :
    At 242 s (Post 243 { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 ((2863311531#64).toNat * (BitVec.ofNat 64 x).toNat)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrax, hrcx]
      kfin

theorem blk_hd_c (s : MachineData) (y : BitVec 64) (hrax : s.regs.rax.toBitVec = y) :
    At 243 s (Post 244 { s.regs with rax := .ofBitVec (y.ushiftRight 33) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrax]
      simp (config := { zetaDelta := true }) only [show ((33 : Nat) == 0) = false from rfl,
        show ((33 : Nat) == 1) = false from rfl, show (33 : Nat) < 64 from by decide, ↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af
      try intro of
      kfin

theorem blk_hd_d (s : MachineData) : At 244 s (Post 215 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

theorem magic3bv' (x : Nat) (h : x < 2 ^ 32) :
    (BitVec.ofNat 64 ((2863311531#64).toNat * (BitVec.ofNat 64 x).toNat)).ushiftRight 33 = BitVec.ofNat 64 (x / 3) := by
  rw [show (2863311531#64).toNat = 2863311531 from rfl]
  exact magic3bv x h

/-- Instructions 240-244: `h = (h - 1) / 3`. -/
theorem blk_hdown2 (s : MachineData) (h : Nat) (h1 : 1 ≤ h) (hh : h < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 h) (Q : MachineState → Prop)
    (cont : ∀ d : MachineData, (∃ c : UInt64, d.regs = { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 ((h - 1) / 3)), rcx := c }) → d.zmms = s.zmms → d.dmem = s.dmem →
      d.df = s.df → At 215 d Q) : At 240 s Q := by
  refine At.seq (blk_hd_a s h h1 hh hrax) fun d1 r1 z1 m1 df1 => ?_
  refine At.seq (blk_hd_b d1 (h - 1) (by rw [r1]) (by rw [r1])) fun d2 r2 z2 m2 df2 => ?_
  refine At.seq (blk_hd_c d2 _ (by rw [r2])) fun d3 r3 z3 m3 df3 => ?_
  refine At.seq (blk_hd_d d3) fun d4 r4 z4 m4 df4 => ?_
  rw [magic3bv' (h - 1) (by omega)] at r3
  exact cont d4 ⟨_, by rw [r4, r3, r2, r1]⟩ (by rw [z4, z3, z2, z1]) (by rw [m4, m3, m2, m1]) (by rw [df4, df3, df2, df1])

end NautyVerified.Hybrid.SgAsm
