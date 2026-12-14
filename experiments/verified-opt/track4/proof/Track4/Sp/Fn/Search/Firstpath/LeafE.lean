import Track4.Sp.Fn.Search.Firstpath.LeafD

/-!
# `firstpathnode0`'s leaf path: `canonlab := lab` (449 to `L40372e`, 482)

* `f2_tail` (464 to 482), `f2s_path` (from 630), `f2q_path` (from 453);
* `f2_copy` (449 to 482): the alias and size tests, both ways.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Fn.Doref (sep_at store_at)
open Track4.Sp.IO (ite_True' ite_False')

section C
attribute [local instance] chunk020_layout
use_sp_prune_avx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The tail of the 16-byte copy (464 to `L40372e`, 482): the last `n % 4` cells. -/
theorem f2_tail (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hrcx : s0.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 31)
    (s : MachineData) (h : FCq pL pD vs wd K n s0 (4 * (n / 4)) s) (Q : MachineState → Prop)
    (hK : ∀ s', FCq pL pD vs wd K n s0 n s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 482⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 464⟩ := by
  have hr13' : s.regs.r13.toBitVec = pL := by rw [h.lk.r13]; exact hr13
  have hrdi' : s.regs.rdi.toBitVec = pD := by rw [h.rdi]; exact hrdi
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
      h.lk.r15, h.lk.df⟩, h.rdi, h.rsi, h.r12⟩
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
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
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
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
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
      h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi, h.rsi, h.r12⟩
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
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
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
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
      laddr
    · rw [lf_cp_val]; exact lf_cp_bytes _
  clear hA2
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (4 * (n / 4) + 2) - BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, e32, lf_cp_val,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, hrcx', lf_sww]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [lf_cp_val, e32, lf_jge (4 * (n / 4) + 2) n (by omega) hn]
  by_cases r2 : n % 4 = 2
  · simp only [decide_eq_true (show n ≤ 4 * (n / 4) + 2 by omega), ite_True']
    have e : 4 * (n / 4) + 2 = n := by omega
    rw [e] at hm2
    exact hK _ ⟨fp_conv (by ac_rfl) hm2, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13,
      h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi, h.rsi, h.r12⟩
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
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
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
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
      laddr
    · rw [lf_cp_val]; exact lf_cp_bytes _
  clear hA3
  exact hK _ ⟨fp_conv (by ac_rfl) hm3, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13,
    h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi, h.rsi, h.r12⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40397e` (630 to 482): the scalar copy of all `n` cells. -/
theorem f2s_path (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (hn : n < 2 ^ 31) (hn1 : 0 < n) (s : MachineData) (hr13 : s.regs.r13.toBitVec = pL)
    (hrdi : s.regs.rdi.toBitVec = pD)
    (hm : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (hK : ∀ s', FCq pL pD vs wd K n s n s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 482⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 630⟩ := by
  have hL := f2s_loop pL pD vs wd K n s hr13 hrdi hn Q (fun s' h' => by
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
  exact hL _ ⟨hm0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ rfl hsi

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 453 to 482: the 16-byte loop and its tail. -/
theorem f2q_path (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (hn : n < 2 ^ 31) (hn4 : 4 ≤ n) (s : MachineData) (hr13 : s.regs.r13.toBitVec = pL)
    (hrdi : s.regs.rdi.toBitVec = pD)
    (hm : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (hK : ∀ s', FCq pL pD vs wd K n s n s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 482⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 453⟩ := by
  have hL := f2q_loop pL pD vs wd K n s hr13 hrdi hn Q
    (fun s' h' => f2_tail pL pD vs wd K n s hr13 hrdi hrcx hn s' h' Q hK) (n / 4 - 0) 0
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
  refine hL _ ⟨hm0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ ?_ ?_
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

/-- What the `canonlab` copy (449 to 482) leaves. -/
structure F2Post (pL pD : BitVec 64) (vs : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s s' : MachineData) : Prop where
  mem : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD vs n ⋆ K)
  lk : LK s s'
  rsi : s'.regs.rsi = s.regs.rsi

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`canonlab := lab`** (449 to `L40372e`, 482), by whichever loop the tests pick. -/
theorem f2_copy (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (hn : n < 2 ^ 31) (hn1 : 0 < n) (s : MachineData) (hr13 : s.regs.r13.toBitVec = pL)
    (hrdi : s.regs.rdi.toBitVec = pD) (hrdx : s.regs.rdx.toBitVec = pD - (pL + 4#64))
    (r12 : BitVec 64)
    (hr12 : s.regs.r12.toBitVec = r12.replaceLow (BitVec.ofNat 8 (decide (3 < n)).toNat))
    (hm : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (hK : ∀ s', F2Post pL pD vs K n s s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 482⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 449⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have e12 : s.regs.r12.toNat = (r12.replaceLow (BitVec.ofNat 8 (decide (3 < n)).toNat)).toNat := by
    rw [← UInt64.toNat_toBitVec, hr12]
  sym =>
  kstep 1
  tactic =>
  rename_i y _
  have hy : y = pD - (pL + 4#64) - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, hrdx]
  clear_value y; subst hy
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.Sp.Fn.ofNat_toNat_bv, Track4.Sp.Fn.ofNat_toNat_u64, hrdx]
  rw [Track4.Sp.Fn.jbe_cond _ 8 (by decide)]
  by_cases hal : (pD - (pL + 4#64)).toNat ≤ 8
  · simp only [decide_eq_true hal, ite_True']
    sym => kstep 0; tactic =>
    refine f2s_path pL pD vs wd K n hn hn1 _ ?_ ?_ ?_ ?_ Q fun s' h' => ?_
    · exact hr13
    · exact hrdi
    · exact hm
    · exact hrcx
    exact hK' _ ⟨by have hm := h'.mem; rwa [lcp_full] at hm, ⟨h'.lk.rbx, h'.lk.rbp, h'.lk.rcx,
      h'.lk.rsp, h'.lk.r8, h'.lk.r13, h'.lk.r14, h'.lk.r15, h'.lk.df⟩, h'.rsi⟩
  simp only [decide_eq_false hal, Bool.false_eq_true, ite_False']
  sym =>
  kstep 1
  tactic =>
  rename_i t _
  have ht : t = BitVec.ofNat 8 (decide (3 < n)).toNat := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, e12, lf_replaceLow_low, BitVec.and_self]
    rw [hr12, lf_replaceLow_low]
  clear_value t; subst ht
  sym =>
  kstep 1
  tactic =>
  by_cases h3 : 3 < n
  · simp only [decide_eq_true h3, show (BitVec.ofNat 8 true.toNat == BitVec.zero 8) = false by decide,
      Bool.false_eq_true, ite_False']
    sym => kstep 0; tactic =>
    refine f2q_path pL pD vs wd K n hn (by omega) _ ?_ ?_ ?_ ?_ Q fun s' h' => ?_
    · exact hr13
    · exact hrdi
    · exact hm
    · exact hrcx
    exact hK' _ ⟨by have hm := h'.mem; rwa [lcp_full] at hm, ⟨h'.lk.rbx, h'.lk.rbp, h'.lk.rcx,
      h'.lk.rsp, h'.lk.r8, h'.lk.r13, h'.lk.r14, h'.lk.r15, h'.lk.df⟩, h'.rsi⟩
  · simp only [decide_eq_false h3, show (BitVec.ofNat 8 false.toNat == BitVec.zero 8) = true by decide,
      ite_True']
    sym => kstep 0; tactic =>
    refine f2s_path pL pD vs wd K n hn hn1 _ ?_ ?_ ?_ ?_ Q fun s' h' => ?_
    · exact hr13
    · exact hrdi
    · exact hm
    · exact hrcx
    exact hK' _ ⟨by have hm := h'.mem; rwa [lcp_full] at hm, ⟨h'.lk.rbx, h'.lk.rbp, h'.lk.rcx,
      h'.lk.rsp, h'.lk.r8, h'.lk.r13, h'.lk.r14, h'.lk.r15, h'.lk.df⟩, h'.rsi⟩

end C

end Track4.Sp.Search.Firstpath
