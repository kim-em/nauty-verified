import Track4.Sp.Fn.Search.Firstpath.LeafB

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Fn.Doref (sep_at store_at)
open Track4.Sp.IO (ite_True' ite_False')

theorem lea_m1_32 (r : BitVec 64) (m : Nat) (c : Int64) (hr : r.setWidth 32 = BitVec.ofNat 32 m)
    (h1 : 1 ≤ m) (hm : m < 2 ^ 31) (hc : c.toInt = -1) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 c.toInt) = BitVec.ofNat 32 (m - 1) := by
  have h := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofInt 64 c.toInt).toNat = 2 ^ 64 - 1 := by
    rw [hc, BitVec.toNat_ofInt]; decide
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, e, BitVec.toNat_ofNat]
  have := r.isLt
  omega

section C
attribute [local instance] chunk020_layout
use_sp_prune_avx

theorem lf_and_m4 (x : Nat) (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x &&& 4294967292#32 = BitVec.ofNat 32 (4 * (x / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, show 4294967292 % 2 ^ 32 = 2 ^ 32 - 4 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]
  have e1 : (2 : Nat) ^ 32 - 4 = (2 ^ 30 - 1) <<< 2 := by decide
  have e2 : 4 * (x / 4) = (x >>> 2) <<< 2 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : 2 ≤ i
  · rw [show 2 + (i - 2) = i by omega]
    by_cases h32 : i < 32
    · simp [hi, show i - 2 < 30 by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

theorem lf_and3 (x : BitVec 64) (n : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 n) :
    BitVec.ofNat 8 x.toNat &&& 3#8 = BitVec.ofNat 8 (n % 4) := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 3 % 2 ^ 8 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `jge` after `cmp b, a` (32-bit, both below `2^31`): `b ≤ a`. -/
theorem lf_jge (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ==
      ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
        (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt)) = decide (b ≤ a) := by
  rw [toInt_ofNat32 ha, toInt_ofNat32 hb]
  by_cases h : b ≤ a
  · have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e, toInt_ofNat32 (by omega), BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_true h]
    have : ¬ 2 ^ 31 ≤ (a - b) % 2 ^ 32 := by omega
    simp [this]
    omega
  · have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (2 ^ 32 - (b - a)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e, BitVec.msb_eq_decide]
    have hti : (BitVec.ofNat 32 (2 ^ 32 - (b - a))).toInt = (a : Int) - b := by
      rw [BitVec.toInt_eq_toNat_bmod]; simp only [BitVec.toNat_ofNat]
      rw [Int.bmod_def]; omega
    rw [hti]
    simp only [BitVec.toNat_ofNat, decide_eq_false h]
    have : 2 ^ 31 ≤ (2 ^ 32 - (b - a)) % 2 ^ 32 := by omega
    simp [this]

/-- `jle` after `cmp c, a` (32-bit, both below `2^31`): `a ≤ c`. -/
theorem lf_jle (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    (((BitVec.ofNat 32 a - BitVec.ofNat 32 c).msb != ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 c).toInt)) ||
      (BitVec.ofNat 32 a - BitVec.ofNat 32 c) == BitVec.zero 32) = decide (a ≤ c) := by
  have h1 := lf_jge a c ha hc
  have h2 : (BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) = decide (a = c) := by
    by_cases h : a = c
    · subst h; simp [BitVec.zero]
    · simp only [decide_eq_false h, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this
      omega
  rw [h2]
  revert h1
  cases (BitVec.ofNat 32 a - BitVec.ofNat 32 c).msb <;>
    cases ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 c).toInt) <;>
    intro h1 <;> simp at h1 ⊢ <;> omega

theorem lf_sw (k : Nat) (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem lf_sw32 (k : Nat) : (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem lf_ofNat64_toInt (k : Nat) (hk : k < 2 ^ 63) : (BitVec.ofNat 64 k).toInt = (k : Int) := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem lf_r10 (k : Nat) (hk : k < 2 ^ 31) :
    0#64 + BitVec.ofInt 64 ((BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 k).toNat)).toInt *
      ((4 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * k) := by
  have e1 : BitVec.ofNat 32 (BitVec.ofNat 64 k).toNat = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  rw [e1, lf_sw k (by omega), lf_ofNat64_toInt k (by omega),
    show Int64.toInt 0 = 0 from rfl, Track4.Sp.Fn.ofInt_zero64,
    show (k : Int) * ((4 : Nat) : Int) = ((4 * k : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast, BitVec.zero_add, BitVec.add_zero]

theorem lf_sww (y : BitVec 32) : (BitVec.setWidth 64 y).setWidth 32 = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := y.isLt
  omega

theorem lf_inc32 {x : BitVec 64} {k : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 k) (d : Nat)
    (c : Int64) (hc : c.toInt = (d : Int)) (hk : k + d < 2 ^ 32) :
    BitVec.setWidth 32 (x + BitVec.ofInt 64 c.toInt) = BitVec.ofNat 32 (k + d) := by
  rw [hc, BitVec.ofInt_natCast]
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The tail of the 16-byte copy (420 to `L403676`, 438): the last `n % 4` cells. -/
theorem f1_tail (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hrcx : s0.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 31)
    (s : MachineData) (h : FCp pL pD vs wd K n s0 (4 * (n / 4)) s) (Q : MachineState → Prop)
    (hK : ∀ s', FCp pL pD vs wd K n s0 n s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 438⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 420⟩ := by
  have hr13' : s.regs.r13.toBitVec = pL := by rw [h.lk.r13]; exact hr13
  have hrdx' : s.regs.rdx.toBitVec = pD := by rw [h.rdx]; exact hrdx
  have hrcx' : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [h.lk.rcx]; exact hrcx
  have e32 : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 n := by
    rw [← hrcx']; exact BitVec.ofNat_toNat _ _
  sym =>
  kstep 3
  tactic =>
  rename_i a _ t _
  have ha : a = BitVec.ofNat 32 (4 * (n / 4)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, e32, lf_cp_val]
    exact lf_and_m4 n (by omega)
  have ht : t = BitVec.ofNat 8 (n % 4) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_bv]
    exact lf_and3 _ n hrcx'
  clear_value a t; subst ha ht
  by_cases r0 : n % 4 = 0
  · have hz : (BitVec.ofNat 8 (n % 4) == BitVec.zero 8) = true := by rw [r0]; decide
    simp only [hz, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    have e : 4 * (n / 4) = n := by omega
    rw [e] at h
    exact hK _ ⟨h.mem, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13, h.lk.r14,
      h.lk.r15, h.lk.df⟩, h.rdx, h.rsi, h.r9, h.r12⟩
  have hz : (BitVec.ofNat 8 (n % 4) == BitVec.zero 8) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_False']
  sym =>
  kstep 1
  tactic =>
  simp only [lf_cp_val, lf_sw (4 * (n / 4)) (by omega)]
  have hq : 4 * (n / 4) < n := by omega
  obtain ⟨F1, h1⟩ := CellsAt.load h.mem (i := 4 * (n / 4)) hq
  have hm' : s.dmem =⋆ CellsAt 4 pD (lcp vs wd (4 * (n / 4))) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  obtain ⟨F2, h2⟩ := CellsAt.load hm' (i := 4 * (n / 4)) hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h1 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr13']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at h2 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ CellsAt 4 pD (lcp vs wd (4 * (n / 4) + 1)) n ⋆ (CellsAt 4 pL vs n ⋆ K) := by
    rw [← hA1, lcp_succ]
    refine store_at (a' := cellAddr 4 pD (4 * (n / 4))) ?_
      (lf_store_bytes (v' := vs (4 * (n / 4))) ?_ (CellsAt.store hm' hq _))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx']
      laddr
    · rw [lf_cp_val]; exact lf_cp_bytes _
  clear hA1
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [lf_inc32 (lf_sw32 (4 * (n / 4))) 1 _ (by decide) (by omega),
    lf_r10 (4 * (n / 4)) (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (4 * (n / 4) + 1) - BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, e32, lf_cp_val,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, hrcx', lf_sww]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [lf_cp_val, e32, lf_jge (4 * (n / 4) + 1) n (by omega) hn]
  by_cases r1 : n % 4 = 1
  · simp only [decide_eq_true (show n ≤ 4 * (n / 4) + 1 by omega), ite_True']
    have e : 4 * (n / 4) + 1 = n := by omega
    rw [e] at hm1
    exact hK _ ⟨fp_conv (by ac_rfl) hm1, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13,
      h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdx, h.rsi, h.r9, h.r12⟩
  simp only [decide_eq_false (show ¬n ≤ 4 * (n / 4) + 1 by omega), Bool.false_eq_true, ite_False']
  have hq1 : 4 * (n / 4) + 1 < n := by omega
  have hm1' : dm1 =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd (4 * (n / 4) + 1)) n ⋆ K) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨F3, h3⟩ := CellsAt.load hm1' (i := 4 * (n / 4) + 1) hq1
  obtain ⟨F4, h4⟩ := CellsAt.load hm1 (i := 4 * (n / 4) + 1) hq1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h3 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr13']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 32 (4 * (n / 4) + 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, lf_cp_val,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, lf_sw32]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  clear_value w; subst hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h4 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 : dm2 =⋆ CellsAt 4 pD (lcp vs wd (4 * (n / 4) + 2)) n ⋆ (CellsAt 4 pL vs n ⋆ K) := by
    rw [← hA2, show 4 * (n / 4) + 2 = 4 * (n / 4) + 1 + 1 by omega, lcp_succ]
    refine store_at (a' := cellAddr 4 pD (4 * (n / 4) + 1)) ?_
      (lf_store_bytes (v' := vs (4 * (n / 4) + 1)) ?_ (CellsAt.store hm1 hq1 _))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx']
      laddr
    · rw [lf_cp_val]; exact lf_cp_bytes _
  clear hA2
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 n - BitVec.ofNat 32 (4 * (n / 4) + 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, e32, lf_cp_val,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, hrcx', lf_sww]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [lf_cp_val, e32, lf_jle n (4 * (n / 4) + 2) hn (by omega)]
  by_cases r2 : n % 4 = 2
  · simp only [decide_eq_true (show n ≤ 4 * (n / 4) + 2 by omega), ite_True']
    have e : 4 * (n / 4) + 2 = n := by omega
    rw [e] at hm2
    exact hK _ ⟨fp_conv (by ac_rfl) hm2, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13,
      h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdx, h.rsi, h.r9, h.r12⟩
  simp only [decide_eq_false (show ¬n ≤ 4 * (n / 4) + 2 by omega), Bool.false_eq_true, ite_False']
  have hq2 : 4 * (n / 4) + 2 < n := by omega
  have hm2' : dm2 =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd (4 * (n / 4) + 2)) n ⋆ K) :=
    fp_conv (by ac_rfl) hm2
  obtain ⟨F5, h5⟩ := CellsAt.load hm2' (i := 4 * (n / 4) + 2) hq2
  obtain ⟨F6, h6⟩ := CellsAt.load hm2 (i := 4 * (n / 4) + 2) hq2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h5 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr13']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at h6 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 : dm3 =⋆ CellsAt 4 pD (lcp vs wd n) n ⋆ (CellsAt 4 pL vs n ⋆ K) := by
    rw [← hA3, show n = 4 * (n / 4) + 2 + 1 by omega, lcp_succ, ← show n = 4 * (n / 4) + 2 + 1 by omega]
    refine store_at (a' := cellAddr 4 pD (4 * (n / 4) + 2)) ?_
      (lf_store_bytes (v' := vs (4 * (n / 4) + 2)) ?_ (CellsAt.store hm2 hq2 _))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx']
      laddr
    · rw [lf_cp_val]; exact lf_cp_bytes _
  clear hA3
  exact hK _ ⟨fp_conv (by ac_rfl) hm3, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13,
    h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdx, h.rsi, h.r9, h.r12⟩

theorem lf_sw64 (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 32)
    (h : x.setWidth 32 = BitVec.ofNat 32 n) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x.toNat) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_toNat, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40395e` (619 to 438): the scalar copy of all `n` cells. -/
theorem f1s_path (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (hn : n < 2 ^ 31) (hn1 : 0 < n) (s : MachineData) (hr13 : s.regs.r13.toBitVec = pL)
    (hrdx : s.regs.rdx.toBitVec = pD)
    (hm : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (hK : ∀ s', FCp pL pD vs wd K n s n s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 438⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 619⟩ := by
  have hL := f1s_loop pL pD vs wd K n s hr13 hrdx hn Q (fun s' h' => by
    sym => kstep 1; tactic => exact hK s' h') (n - 0) 0 rfl hn1
  clear hK
  have hm0 : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd 0) n ⋆ K) := by
    rw [lcp_zero]; exact hm
  have hsi := lf_sw64 s.regs.rcx.toBitVec n (by omega) hrcx
  sym =>
  kstep 4
  tactic =>
  rename_i v _
  have hv : v = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value v; subst hv
  exact hL _ ⟨hm0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ rfl hsi

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 409 to 438: the 16-byte loop and its tail. -/
theorem f1q_path (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (hn : n < 2 ^ 31) (hn4 : 4 ≤ n) (s : MachineData) (hr13 : s.regs.r13.toBitVec = pL)
    (hrdx : s.regs.rdx.toBitVec = pD)
    (hm : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (hK : ∀ s', FCp pL pD vs wd K n s n s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 438⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 409⟩ := by
  have hL := f1q_loop pL pD vs wd K n s hr13 hrdx hn Q
    (fun s' h' => f1_tail pL pD vs wd K n s hr13 hrdx hrcx hn s' h' Q hK) (n / 4 - 0) 0
    rfl (by omega)
  clear hK
  have hm0 : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd (4 * 0)) n ⋆ K) := by
    rw [Nat.mul_zero, lcp_zero]; exact hm
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  refine hL _ ⟨hm0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.xor_self]
    rfl
  · have e32 : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 n := by
      rw [← hrcx]; exact BitVec.ofNat_toNat _ _
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, e32, lf_sww]
    have esh : ((BitVec.ofNat 32 n).ushiftRight 2).toNat = n / 4 := by
      show ((BitVec.ofNat 32 n) >>> 2).toNat = n / 4
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega

/-- `seta` after `cmp $2, %x` (32-bit): `2 < x`. -/
theorem lf_seta (a : Nat) (ha : a < 2 ^ 32) :
    (!((BitVec.ofNat 32 a - 2#32).unsigned != (BitVec.ofNat 32 a).unsigned - (2#32).unsigned) &&
      !(BitVec.ofNat 32 a - 2#32 == BitVec.zero 32)) = decide (2 < a) := by
  by_cases h : 2 < a
  · simp only [h, decide_true, Bool.and_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq,
      beq_eq_false_iff_ne, ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_sub] at this; omega
  · simp only [h, decide_false, Bool.and_eq_false_iff, Bool.not_eq_false', bne_iff_ne, ne_eq,
      beq_iff_eq]
    by_cases h2 : a = 2
    · right; subst h2; decide
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem lf_replaceLow_low (r : BitVec 64) (b : BitVec 8) :
    BitVec.ofNat 8 (r.replaceLow b).toNat = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  change (r.replaceLow b).getLsbD i = b.getLsbD i
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth,
    show i < 64 by omega, decide_true, Bool.true_and]
  rw [show (r.drop 8).append b = r.drop 8 ++ b from rfl, BitVec.getLsbD_append]
  simp [hi]

/-- What the `firstlab` copy (399 to 438) leaves. -/
structure F1Post (pL pD : BitVec 64) (vs : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s s' : MachineData) : Prop where
  mem : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD vs n ⋆ K)
  lk : LK s s'
  rsi : s'.regs.rsi = s.regs.rsi
  r9 : s'.regs.r9.toBitVec = pL + 4#64
  r12 : s'.regs.r12.toBitVec =
    s.regs.r12.toBitVec.replaceLow (BitVec.ofNat 8 (decide (3 < n)).toNat)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`firstlab := lab`** (399 to `L403676`, 438), by whichever loop the alias and size tests
pick. -/
theorem f1_copy (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (hn : n < 2 ^ 31) (hn1 : 0 < n) (s : MachineData) (hr13 : s.regs.r13.toBitVec = pL)
    (hrdx : s.regs.rdx.toBitVec = pD)
    (hm : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (hK : ∀ s', F1Post pL pD vs K n s s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 438⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 399⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [lea_m1_32 _ n _ hrcx hn1 hn (by decide)]
  sym =>
  kstep 1
  tactic =>
  have e9 : ∀ x : UInt64, x.toBitVec = pL →
      BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 4)) = pL + 4#64 := by
    intro x hx
    rw [Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64, BitVec.add_zero,
      BitVec.setWidth_eq, hx]; rfl
  simp only [address_size, e9 _ hr13]
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (n - 1) - 2#32 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, lf_cp_val]
  clear_value v; subst hv
  sym =>
  kstep 2
  tactic =>
  simp only [lf_cp_val, lf_seta (n - 1) (by omega),
    show decide (2 < n - 1) = decide (3 < n) from decide_eq_decide.2 (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i x _
  have hx : x = pD - (pL + 4#64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, hrdx]
  clear_value x; subst hx
  sym =>
  kstep 1
  tactic =>
  rename_i y _
  have hy : y = pD - (pL + 4#64) - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv]
  clear_value y; subst hy
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.Sp.Fn.ofNat_toNat_bv]
  rw [Track4.Sp.Fn.jbe_cond _ 8 (by decide)]
  by_cases hal : (pD - (pL + 4#64)).toNat ≤ 8
  · simp only [decide_eq_true hal, ite_True']
    sym => kstep 0; tactic =>
    refine f1s_path pL pD vs wd K n hn hn1 _ ?_ ?_ ?_ ?_ Q fun s' h' => ?_
    · exact hr13
    · exact hrdx
    · exact hm
    · exact hrcx
    exact hK' _ ⟨by have hm := h'.mem; rwa [lcp_full] at hm, ⟨h'.lk.rbx, h'.lk.rbp, h'.lk.rcx,
      h'.lk.rsp, h'.lk.r8, h'.lk.r13, h'.lk.r14, h'.lk.r15, h'.lk.df⟩, h'.rsi, by rw [h'.r9],
      by rw [h'.r12]⟩
  simp only [decide_eq_false hal, Bool.false_eq_true, ite_False']
  sym =>
  kstep 1
  tactic =>
  rename_i t _
  have ht : t = BitVec.ofNat 8 (decide (3 < n)).toNat := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, UInt64.toNat_toBitVec, lf_replaceLow_low, BitVec.and_self]
  clear_value t; subst ht
  sym =>
  kstep 1
  tactic =>
  by_cases h3 : 3 < n
  · simp only [decide_eq_true h3, show (BitVec.ofNat 8 true.toNat == BitVec.zero 8) = false by decide,
      Bool.false_eq_true, ite_False']
    sym => kstep 0; tactic =>
    refine f1q_path pL pD vs wd K n hn (by omega) _ ?_ ?_ ?_ ?_ Q fun s' h' => ?_
    · exact hr13
    · exact hrdx
    · exact hm
    · exact hrcx
    exact hK' _ ⟨by have hm := h'.mem; rwa [lcp_full] at hm, ⟨h'.lk.rbx, h'.lk.rbp, h'.lk.rcx,
      h'.lk.rsp, h'.lk.r8, h'.lk.r13, h'.lk.r14, h'.lk.r15, h'.lk.df⟩, h'.rsi, by rw [h'.r9],
      by rw [h'.r12, decide_eq_true h3]⟩
  · simp only [decide_eq_false h3, show (BitVec.ofNat 8 false.toNat == BitVec.zero 8) = true by decide,
      ite_True']
    sym => kstep 0; tactic =>
    refine f1s_path pL pD vs wd K n hn hn1 _ ?_ ?_ ?_ ?_ Q fun s' h' => ?_
    · exact hr13
    · exact hrdx
    · exact hm
    · exact hrcx
    exact hK' _ ⟨by have hm := h'.mem; rwa [lcp_full] at hm, ⟨h'.lk.rbx, h'.lk.rbp, h'.lk.rcx,
      h'.lk.rsp, h'.lk.r8, h'.lk.r13, h'.lk.r14, h'.lk.r15, h'.lk.df⟩, h'.rsi, by rw [h'.r9],
      by rw [h'.r12, decide_eq_false h3]⟩

end C
end Track4.Sp.Search.Firstpath
