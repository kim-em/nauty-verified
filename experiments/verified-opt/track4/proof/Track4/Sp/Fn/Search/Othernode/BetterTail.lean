import Track4.Sp.Fn.Search.Othernode.BetterLoop
import Track4.Shared.Fn.Refine1.PlaceBase

/-!
# `othernode0`: the better leaf's copy, the last cells after the 16-byte loop (152 to 170)

* `otail1` (156), `ocq_tail` (152): the up to three cells after the 16-byte loop.
* `OCpOut`, `OCpOut.of`: what the whole copy (132 to 170) gives back. The copy itself (`ocopy`,
  `ocopy_b`) is in `BetterEntry`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (fp_conv ofInt_ptr)
open Track4.Sp.IO (rip_addr)
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem ot_zf8 (x : BitVec 64) (n : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 n) :
    ((x.setWidth 8 &&& 3#8) == BitVec.zero 8) = decide (n % 4 = 0) := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  have e : (x.setWidth 8 &&& 3#8) = BitVec.ofNat 8 (n % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (3 : Nat) % 2 ^ 8 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [e]
  by_cases h4 : n % 4 = 0
  · simp [h4]
  · rw [decide_eq_false h4]
    apply beq_false_of_ne
    intro hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    simp at this
    omega

theorem ot_sw64n (k : Nat) (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ot_and_m4 (x : Nat) (hx : x < 2 ^ 32) :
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

theorem odm1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := by decide

theorem od1 : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := rfl

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 156 to 170: cell `4 (n / 4)`, then `otail2`. -/
theorem otail1 (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hr9 : s0.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) (hq : 4 * (n / 4) < n) (s : MachineData)
    (h : OCp pL pD vs wd K n s0 (4 * (n / 4)) s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4)))
    (Q : MachineState → Prop)
    (hK : ∀ s', OCp pL pD vs wd K n s0 n s' →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 170⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 156⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have hr12' : s.regs.r12.toBitVec = pL := by rw [h.r12]; exact hr12
  have hrdx' : s.regs.rdx.toBitVec = pD := by rw [h.rdx]; exact hrdx
  have hb : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [h.r9]; exact hr9
  sym =>
  kstep 1
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s1 hs => ?_
  have hrsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * (n / 4)) := by
    subst hs
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.Refine1.Place.u64_ofNat, hrax]
    exact ot_sw64n (4 * (n / 4)) (by omega)
  have h1 : OCp pL pD vs wd K n s0 (4 * (n / 4)) s1 := by
    subst hs; exact ⟨h.mem, h.r12, h.rdx, h.rsp, h.rbx, h.rbp, h.r9, h.r13, h.r14, h.r15, h.df⟩
  have hra1 : s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4)) := by
    subst hs; exact hrax
  have hb1 : s1.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by subst hs; exact hb
  have hr12a : s1.regs.r12.toBitVec = pL := by subst hs; exact hr12'
  have hrdxa : s1.regs.rdx.toBitVec = pD := by subst hs; exact hrdx'
  clear hs h
  obtain ⟨F1, hL⟩ := CellsAt.load h1.mem (i := 4 * (n / 4)) hq
  have hm' : s1.dmem =⋆ CellsAt 4 pD (ocp vs wd (4 * (n / 4))) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
    fp_conv (by ac_rfl) h1.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at hL ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr12a, hrsi, bsc1, bsc4]
    otaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at (CellsAt.load hm' (i := 4 * (n / 4)) hq).choose_spec ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdxa, hrsi, bsc1, bsc4]
    otaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s2 hs => ?_
  have hm2 : s2.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd (4 * (n / 4) + 1)) n ⋆ K) := by
    subst hs
    rw [ocp_succ]
    refine fp_conv (by ac_rfl) (store_at (a' := cellAddr 4 pD (4 * (n / 4))) ?_
      (store_bytes (v' := vs (4 * (n / 4))) ?_ (CellsAt.store hm' hq _)))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdxa, hrsi, bsc1, bsc4]
      otaddr
    · rw [cp_val]; exact cp_bytes _
  have h2 : OCp pL pD vs wd K n s0 (4 * (n / 4) + 1) s2 := by
    subst hs; exact ⟨hm2, h1.r12, h1.rdx, h1.rsp, h1.rbx, h1.rbp, h1.r9, h1.r13, h1.r14, h1.r15, h1.df⟩
  have hrcx2 : s2.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) := by
    subst hs
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrsi, bsc1, bsc4]
    otaddr
  have hra2 : s2.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4)) := by
    subst hs; exact hra1
  have hb2 : s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by subst hs; exact hb1
  clear hs hm2 hm' hL h1
  sym =>
  kstep 1
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s3 hs => ?_
  have hesi : s3.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4) + 1) := by
    subst hs
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Sp.Fn.ofInt_zero64, Track4.Sp.Fn.ofInt_disp_zero,
      BitVec.add_zero, od1, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide)]
    bv_omega
  have h3 : OCp pL pD vs wd K n s0 (4 * (n / 4) + 1) s3 := by
    subst hs; exact ⟨h2.mem, h2.r12, h2.rdx, h2.rsp, h2.rbx, h2.rbp, h2.r9, h2.r13, h2.r14, h2.r15, h2.df⟩
  have hra3 : s3.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4)) := by
    subst hs; exact hra2
  have hrcx3 : s3.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) := by subst hs; exact hrcx2
  have hb3 : s3.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by subst hs; exact hb2
  clear hs h2
  sym =>
  kstep 1
  tactic =>
  rename_i d fl
  have hle : (fl.sf != fl.of || fl.zf) = decide (n ≤ 4 * (n / 4) + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hb3, hesi]
    exact cmp_le32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  by_cases hle2 : n ≤ 4 * (n / 4) + 1
  · simp only [decide_eq_true hle2, ↓reduceIte]
    sym => kstep 0; tactic =>
    have e : 4 * (n / 4) + 1 = n := by omega
    rw [e] at h3
    exact hK' _ ⟨h3.mem, h3.r12, h3.rdx, h3.rsp, h3.rbx, h3.rbp, h3.r9, h3.r13, h3.r14, h3.r15, h3.df⟩
  · simp only [decide_eq_false hle2, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine otail2 pL pD vs wd K n s0 hr12 hrdx hr9 hn (by omega)
      ({ regs := s3.regs, zmms := s3.zmms, status := fl, df := s3.df, dmem := s3.dmem,
         rom := s3.rom } : MachineData) ?_ hra3 hrcx3 Q hK'
    exact ⟨h3.mem, h3.r12, h3.rdx, h3.rsp, h3.rbx, h3.rbp, h3.r9, h3.r13, h3.r14, h3.r15, h3.df⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 152 to 170: after the 16-byte loop, the last `n % 4` cells. -/
theorem ocq_tail (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hr9 : s0.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) (s : MachineData)
    (h : OCp pL pD vs wd K n s0 (4 * (n / 4)) s) (Q : MachineState → Prop)
    (hK : ∀ s', OCp pL pD vs wd K n s0 n s' →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 170⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 152⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have hb : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [h.r9]; exact hr9
  sym =>
  kstep 3
  tactic =>
  rename_i va _ vt _
  have hva : va = BitVec.ofNat 32 (4 * (n / 4)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
      Track4.Fn.Refine1.Place.u64_ofNat, hb]
    exact ot_and_m4 n (by omega)
  have hz : (vt == BitVec.zero 8) = decide (n % 4 = 0) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact ot_zf8 _ n hb
  clear_value va vt
  subst hva
  simp only [hz]
  sym =>
  kstep 1
  tactic =>
  by_cases h4 : n % 4 = 0
  · simp only [decide_eq_true h4, ↓reduceIte]
    sym => kstep 0; tactic =>
    have e : 4 * (n / 4) = n := by omega
    rw [e] at h
    exact hK' _ ⟨h.mem, h.r12, h.rdx, h.rsp, h.rbx, h.rbp, h.r9, h.r13, h.r14, h.r15, h.df⟩
  · simp only [decide_eq_false h4, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine otail1 pL pD vs wd K n s0 hr12 hrdx hr9 hn (by omega) _ ?_ ?_ Q hK'
    · exact ⟨h.mem, h.r12, h.rdx, h.rsp, h.rbx, h.rbp, h.r9, h.r13, h.r14, h.r15, h.df⟩
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (4 * (n / 4)))) = _
      rw [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]

/-- The registers and memory the copy (132 to 170) gives back. -/
structure OCpOut (bs : NautyF → Int) (pL pD : BitVec 64) (vs : Nat → Int) (K : Mem 64 → Prop)
    (n : Nat) (s s' : MachineData) : Prop where
  mem : s'.dmem =⋆ nautyR.At bs ⋆ (CellsAt 4 pL vs n ⋆ (CellsAt 4 pD vs n ⋆ K))
  rsp : s'.regs.rsp = s.regs.rsp
  rbx : s'.regs.rbx = s.regs.rbx
  rbp : s'.regs.rbp = s.regs.rbp
  r12 : s'.regs.r12 = s.regs.r12
  r13 : s'.regs.r13 = s.regs.r13
  r14 : s'.regs.r14 = s.regs.r14
  r15 : s'.regs.r15 = s.regs.r15
  r9 : s'.regs.r9 = s.regs.r9
  df : s'.df = s.df

theorem OCpOut.of {bs : NautyF → Int} {pL pD : BitVec 64} {vs wd : Nat → Int} {K : Mem 64 → Prop}
    {n : Nat} {s s0 s' : MachineData} (h : OCp pL pD vs wd (nautyR.At bs ⋆ K) n s0 n s')
    (e1 : s0.regs.rsp = s.regs.rsp) (e2 : s0.regs.rbx = s.regs.rbx) (e3 : s0.regs.rbp = s.regs.rbp)
    (e4 : s0.regs.r12 = s.regs.r12) (e5 : s0.regs.r13 = s.regs.r13) (e6 : s0.regs.r14 = s.regs.r14)
    (e7 : s0.regs.r15 = s.regs.r15) (e8 : s0.regs.r9 = s.regs.r9) (e9 : s0.df = s.df) :
    OCpOut bs pL pD vs K n s s' := by
  have hm : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD vs n ⋆ (nautyR.At bs ⋆ K)) := by
    have hm0 := h.mem; rw [ocp_full] at hm0; exact hm0
  exact ⟨fp_conv (by ac_rfl) hm, h.rsp.trans e1, h.rbx.trans e2,
    h.rbp.trans e3, h.r12.trans e4, h.r13.trans e5, h.r14.trans e6, h.r15.trans e7, h.r9.trans e8,
    h.df.trans e9⟩


end C

end Track4.Sp.Search.Othernode
