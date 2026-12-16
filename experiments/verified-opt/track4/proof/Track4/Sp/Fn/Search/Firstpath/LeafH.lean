import Track4.Sp.Fn.Search.Firstpath.LeafG
import Track4.Shared.Fn.Refine1.PlaceAct

/-!
# `firstpathnode0`'s leaf path: the `canoncode` copy's last cells

* `c8_step`: the 8-byte step `L4037a8` (517): four cells, then to 540 or the tail;
* `cc_tail`: the tail `L4037be` (525 to 540): the last one to three cells.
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

/-- What the `canoncode` copy leaves at 540: `L` cells done, `LK`, `rdi` kept. -/
structure CCPost (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N : Nat)
    (s0 : MachineData) (L : Nat) (s : MachineData) : Prop where
  mem : s.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd L) N ⋆ K)
  lk : LK s0 s
  rdi : s.regs.rdi = s0.regs.rdi

theorem grpB_len8 (vs : Nat → Int) (i : Nat) : (grpB 2 vs i 4).length = 8 := by
  rw [grpB_length]

theorem lf_v8 (w : List UInt8) (hw : w.length = 8) :
    Int.toBytes 8 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofInt 64 (Int.ofBytes w)).toNat).toNat).toInt = w := by
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact Track4.Fn.Refine1.Place.qtoBytes_ofInt_ofBytes 8 w hw

theorem lf_sext (i : Nat) (hi : i < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
  have hm : (BitVec.ofNat 32 i).msb = false := by
    simp only [BitVec.msb_eq_decide, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem lf_lea2 (i : Nat) (hi : i < 2 ^ 62) :
    BitVec.ofNat 64 i + BitVec.ofInt 64 ((BitVec.ofNat 64 i).toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (2 * i) := by
  rw [lf_ofNat64_toInt i (by omega), show Int64.toInt 0 = 0 from rfl, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero, show (i : Int) * ((1 : Nat) : Int) = ((i : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- `jl` after `cmp b, a` (32-bit, both below `2^31`): `a < b`. -/
theorem lf_jl (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb !=
      ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
        (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt)) = decide (a < b) := by
  have h1 := lf_jge a b ha hb
  revert h1
  cases (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb <;>
    cases ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt) <;>
    intro h1 <;> simp at h1 ⊢ <;> omega

section C
attribute [local instance] chunk020_layout
use_sp_prune_avx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The 8-byte step `L4037a8` (517): cells `i .. i+3`, with `4 ≤ L - i ≤ 7`. -/
theorem c8_step (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (s0 : MachineData) (hrsi : s0.regs.rsi.toBitVec = pS) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hN : N < 2 ^ 31) (hL : L ≤ N) (i : Nat) (hi4 : i + 4 ≤ L) (hi7 : L ≤ i + 7)
    (s : MachineData) (h : FCc pS pD vs wd K N s0 i s)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (L - i)) (Q : MachineState → Prop)
    (hk : ∀ s', FCc pS pD vs wd K N s0 (i + 4) s' →
      s'.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (i + 4) →
      Eventually (step1 chunk020.toExecutable) Q
        ⟨s', chunk020.toExecutable.addrOf (if L = i + 4 then 540 else 525)⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 517⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hrsi' : s.regs.rsi.toBitVec = pS := by rw [h.rsi]; exact hrsi
  have hrdi' : s.regs.rdi.toBitVec = pD := by rw [h.rdi]; exact hrdi
  have hq : i + 4 ≤ N := by omega
  have hLq := h.mem
  rw [cells_grp 2 pS vs hq (by decide), sep_assoc] at hLq
  have hm' : s.dmem =⋆ CellsAt 2 pD (lcp vs wd i) N ⋆ (CellsAt 2 pS vs N ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  have hDq := hm'
  rw [cells_grp 2 pD _ hq (by decide), sep_assoc] at hDq
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at hLq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrsi', hrdx]
    laddr
  case h_len => exact grpB_len8 _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at hDq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hrdx]
    laddr
  case h_len => exact grpB_len8 _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd (i + 4)) N ⋆ K) := by
    subst hs
    refine fp_conv (by ac_rfl) (copy_grp hm' hq (by decide) ?_ rfl _ ?_)
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hrdx]
      laddr
    · exact lf_v8 _ (grpB_len8 _ _)
  have hO : FCc pS pD vs wd K N s0 (i + 4) s' := by
    subst hs
    exact ⟨hm1, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13, h.lk.r14,
      h.lk.r15, h.lk.df⟩, h.rdi, h.rsi⟩
  have hr9' : s'.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 i := by subst hs; exact hr9
  have hr10' : s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (L - i) := by
    subst hs; exact hr10
  have e10 : BitVec.ofNat 32 s'.regs.r10.toNat = BitVec.ofNat 32 (L - i) := by
    rw [← hr10']; exact BitVec.ofNat_toNat _ _
  have e9 : BitVec.ofNat 32 s'.regs.r9.toNat = BitVec.ofNat 32 i := by
    rw [← hr9']; exact BitVec.ofNat_toNat _ _
  clear hs hm1 hLq hDq hm'
  sym =>
  kstep 2
  tactic =>
  rename_i a _
  have ha : a = 4#32 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, e10, lf_cp_val]
    rw [lf_and_m4 (L - i) (by omega), show 4 * ((L - i) / 4) = 4 by omega]
  clear_value a; subst ha
  sym =>
  kstep 1
  tactic =>
  rename_i b _
  have hb : b = BitVec.ofNat 32 (i + 4) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, e9]
    have h9 := congrArg BitVec.toNat hr9'
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h9
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  clear_value b; subst hb
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 4 - BitVec.ofNat 32 (L - i) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, e10, BitVec.ofNat_toNat, lf_sww]
    rw [hr10']
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [cond_z32, Track4.Fn.Refine1.Place.ofN32_inj (show 4 < 2 ^ 32 by omega)
    (show L - i < 2 ^ 32 by omega)]
  have hr9n : ∀ x : UInt64, x.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (i + 4)) →
      x.toBitVec.setWidth 32 = BitVec.ofNat 32 (i + 4) := by
    intro x hx; rw [hx]; exact lf_sww _
  by_cases hq4 : L = i + 4
  · simp only [decide_eq_true (show 4 = L - i by omega), ite_True']
    sym => kstep 0; tactic =>
    rw [show (540 : Nat) = if L = i + 4 then 540 else 525 from (if_pos hq4).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi⟩ (hr9n _ rfl)
  · simp only [decide_eq_false (show ¬4 = L - i by omega), Bool.false_eq_true, ite_False']
    sym => kstep 0; tactic =>
    rw [show (525 : Nat) = if L = i + 4 then 540 else 525 from (if_neg hq4).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi⟩ (hr9n _ rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The tail `L4037be` (525 to 540): cells `i .. L - 1`, `1 ≤ L - i ≤ 3`, `L = level + 1`. -/
theorem cc_tail (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (s0 : MachineData) (hrsi : s0.regs.rsi.toBitVec = pS) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hN : N < 2 ^ 31) (hL : L ≤ N) (i : Nat) (hi1 : i + 1 ≤ L) (hi3 : L ≤ i + 3)
    (hrbx : s0.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (L - 1))
    (s : MachineData) (h : FCc pS pD vs wd K N s0 i s)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 i) (Q : MachineState → Prop)
    (hk : ∀ s', CCPost pS pD vs wd K N s0 L s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 540⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 525⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hrsi' : s.regs.rsi.toBitVec = pS := by rw [h.rsi]; exact hrsi
  have hrdi' : s.regs.rdi.toBitVec = pD := by rw [h.rdi]; exact hrdi
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (L - 1) := by
    rw [h.lk.rbx]; exact hrbx
  have e9 : BitVec.ofNat 32 s.regs.r9.toNat = BitVec.ofNat 32 i := by
    rw [← hr9]; exact BitVec.ofNat_toNat _ _
  have hiN : i < N := by omega
  obtain ⟨F1, h1⟩ := CellsAt.load h.mem (i := i) hiN
  have hm' : s.dmem =⋆ CellsAt 2 pD (lcp vs wd i) N ⋆ (CellsAt 2 pS vs N ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  obtain ⟨F2, h2⟩ := CellsAt.load hm' (i := i) hiN
  sym =>
  kstep 2
  tactic =>
  simp only [e9, lf_sext i (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h1 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrsi']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero, BitVec.setWidth_eq, lsc1, Int.mul_one]
  rw [lf_lea2 i (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h2 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 2 _ = dm1
  have hm1 : dm1 =⋆ CellsAt 2 pD (lcp vs wd (i + 1)) N ⋆ (CellsAt 2 pS vs N ⋆ K) := by
    rw [← hA1, lcp_succ]
    refine store_at (a' := cellAddr 2 pD i) ?_
      (lf_store_bytes (v' := vs i) ?_ (CellsAt.store hm' hiN _))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
      laddr
    · rw [lf_cp_val16]; exact lf_cp_bytes2 _
  clear hA1
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [lf_inc32 hr9 1 _ (by decide) (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (L - 1) - BitVec.ofNat 32 (i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, lf_sww, hrbx']
  clear_value v; subst hv
  have ebx : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 (L - 1) := by
    rw [← hrbx']; exact BitVec.ofNat_toNat _ _
  sym =>
  kstep 1
  tactic =>
  simp only [ebx, lf_cp_val, lf_jl (L - 1) (i + 1) (by omega) (by omega)]
  by_cases r1 : L = i + 1
  · simp only [decide_eq_true (show L - 1 < i + 1 by omega), ite_True']
    rw [← r1] at hm1
    exact hk' _ ⟨fp_conv (by ac_rfl) hm1, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8,
      h.lk.r13, h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi⟩
  simp only [decide_eq_false (show ¬L - 1 < i + 1 by omega), Bool.false_eq_true, ite_False']
  have hq1 : i + 1 < N := by omega
  have hm1' : dm1 =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd (i + 1)) N ⋆ K) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨F3, h3⟩ := CellsAt.load hm1' (i := i + 1) hq1
  obtain ⟨F4, h4⟩ := CellsAt.load hm1 (i := i + 1) hq1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h3 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrsi']
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 32 (i + 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, e9]
    have h9 := congrArg BitVec.toNat hr9
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h9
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
  generalize hA2 : Mem.storeInt dm1 _ 2 _ = dm2
  have hm2 : dm2 =⋆ CellsAt 2 pD (lcp vs wd (i + 2)) N ⋆ (CellsAt 2 pS vs N ⋆ K) := by
    rw [← hA2, show i + 2 = i + 1 + 1 by omega, lcp_succ]
    refine store_at (a' := cellAddr 2 pD (i + 1)) ?_
      (lf_store_bytes (v' := vs (i + 1)) ?_ (CellsAt.store hm1 hq1 _))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
      laddr
    · rw [lf_cp_val16]; exact lf_cp_bytes2 _
  clear hA2
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (L - 1) - BitVec.ofNat 32 (i + 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, lf_sww, hrbx', lf_cp_val]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [ebx, lf_cp_val, lf_jl (L - 1) (i + 2) (by omega) (by omega)]
  by_cases r2 : L = i + 2
  · simp only [decide_eq_true (show L - 1 < i + 2 by omega), ite_True']
    rw [← r2] at hm2
    exact hk' _ ⟨fp_conv (by ac_rfl) hm2, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8,
      h.lk.r13, h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi⟩
  simp only [decide_eq_false (show ¬L - 1 < i + 2 by omega), Bool.false_eq_true, ite_False']
  have hq2 : i + 2 < N := by omega
  have hm2' : dm2 =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd (i + 2)) N ⋆ K) :=
    fp_conv (by ac_rfl) hm2
  obtain ⟨F5, h5⟩ := CellsAt.load hm2' (i := i + 2) hq2
  obtain ⟨F6, h6⟩ := CellsAt.load hm2 (i := i + 2) hq2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h5 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrsi']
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
  generalize hA3 : Mem.storeInt dm2 _ 2 _ = dm3
  have hm3 : dm3 =⋆ CellsAt 2 pD (lcp vs wd L) N ⋆ (CellsAt 2 pS vs N ⋆ K) := by
    rw [← hA3, show L = i + 2 + 1 by omega, lcp_succ]
    refine store_at (a' := cellAddr 2 pD (i + 2)) ?_
      (lf_store_bytes (v' := vs (i + 2)) ?_ (CellsAt.store hm2 hq2 _))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi']
      laddr
    · rw [lf_cp_val16]; exact lf_cp_bytes2 _
  clear hA3
  exact hk' _ ⟨fp_conv (by ac_rfl) hm3, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8,
    h.lk.r13, h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi⟩

end C
end Track4.Sp.Search.Firstpath
