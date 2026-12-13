import Track4.Sp.Fn.Search.Firstpath.LeafH

/-!
# `firstpathnode0`'s leaf path: the `canoncode` copy's paths

* `cc_s`: the scalar path `L40399e` (641 to 540);
* `cc_r`: after the 16-byte loop (507 to 540): the 8-byte step and the tail;
* `cc_q`: the vector path (493 to 540), through `L4039c8` (655) when `level ≤ 6`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem lf_msb32 (k : Nat) (hk : k < 2 ^ 31) : (BitVec.ofNat 32 k).msb = false := by
  simp only [BitVec.msb_eq_decide, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega

theorem lf_and_m8 (x : Nat) (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x &&& 4294967288#32 = BitVec.ofNat 32 (8 * (x / 8)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, show 4294967288 % 2 ^ 32 = 2 ^ 32 - 8 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]
  have e1 : (2 : Nat) ^ 32 - 8 = (2 ^ 29 - 1) <<< 3 := by decide
  have e2 : 8 * (x / 8) = (x >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : 3 ≤ i
  · rw [show 3 + (i - 3) = i by omega]
    by_cases h32 : i < 32
    · simp [hi, show i - 3 < 29 by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

theorem lf_jbe32 (x : BitVec 32) (k : Nat) (hk : k < 2 ^ 32) :
    ((x - BitVec.ofNat 32 k).unsigned != x.unsigned - (BitVec.ofNat 32 k).unsigned ||
      x - BitVec.ofNat 32 k == BitVec.zero 32) = decide (x.toNat ≤ k) := by
  have hx := x.isLt
  by_cases h : x.toNat ≤ k
  · simp only [h, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : x.toNat = k
    · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega

theorem lf_lea22 (k L : Nat) (hk : k + 1 = L) (hL : L < 2 ^ 31) :
    BitVec.ofNat 64 k + BitVec.ofInt 64 ((BitVec.ofNat 64 k).toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 2) = BitVec.ofNat 64 (2 * L) := by
  rw [lf_ofNat64_toInt k (by omega), show Int64.toInt 2 = ((2 : Nat) : Int) from rfl,
    show (k : Int) * ((1 : Nat) : Int) = ((k : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

section C
attribute [local instance] chunk020_layout
use_sp_prune_avx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40399e` (641 to 540): the scalar copy of cells `0 .. L - 1`. -/
theorem cc_s (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (hN : N < 2 ^ 31) (hL1 : 1 ≤ L) (hL : L ≤ N) (s : MachineData)
    (hrsi : s.regs.rsi.toBitVec = pS) (hrdi : s.regs.rdi.toBitVec = pD)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (L - 1))
    (hm : s.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD wd N ⋆ K)) (Q : MachineState → Prop)
    (hK : ∀ s', CCPost pS pD vs wd K N s L s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 540⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 641⟩ := by
  have hL' := cs_loop pS pD vs wd K N L s hrsi hrdi hN hL Q (fun s' h' => by
    sym => kstep 1; tactic => exact hK s' ⟨h'.mem, h'.lk, h'.rdi⟩) (L - 0) 0 rfl (by omega)
  clear hK
  have hm0 : s.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd 0) N ⋆ K) := by
    rw [lcp_zero]; exact hm
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero, BitVec.setWidth_eq, hrbp]
  rw [lf_lea22 (L - 1) L (by omega) (by omega)]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value v; subst hv
  exact hL' _ ⟨hm0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ rfl rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After the 16-byte loop (507 to 540): `8 * (L / 8)` cells done; the 8-byte step and the
tail. -/
theorem cc_r (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (s0 : MachineData) (hrsi : s0.regs.rsi.toBitVec = pS) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hN : N < 2 ^ 31) (hL8 : 8 ≤ L) (hL : L ≤ N)
    (hrbx : s0.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (L - 1))
    (s : MachineData) (h : FCc pS pD vs wd K N s0 (8 * (L / 8)) s)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 L) (Q : MachineState → Prop)
    (hK : ∀ s', CCPost pS pD vs wd K N s0 L s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 540⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 507⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have e10 : BitVec.ofNat 32 s.regs.r10.toNat = BitVec.ofNat 32 L := by
    rw [← hr10]; exact BitVec.ofNat_toNat _ _
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (L - 1) := by
    rw [h.lk.rbx]; exact hrbx
  have ebx : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 (L - 1) := by
    rw [← hrbx']; exact BitVec.ofNat_toNat _ _
  sym =>
  kstep 2
  tactic =>
  rename_i a _
  have ha : a = BitVec.ofNat 32 (8 * (L / 8)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, e10, lf_cp_val]
    exact lf_and_m8 L (by omega)
  clear_value a; subst ha
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (8 * (L / 8)) - BitVec.ofNat 32 L := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, e10, BitVec.ofNat_toNat, lf_sww, lf_cp_val]
    rw [hr10]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [cond_z32, Track4.Fn.Refine1.Place.ofN32_inj (show 8 * (L / 8) < 2 ^ 32 by omega)
    (show L < 2 ^ 32 by omega)]
  by_cases r0 : 8 * (L / 8) = L
  · simp only [decide_eq_true r0, ite_True']
    have hm := h.mem
    rw [r0] at hm
    exact hK' _ ⟨hm, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8,
      h.lk.r13, h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi⟩
  simp only [decide_eq_false r0, Bool.false_eq_true, ite_False']
  sym =>
  kstep 2
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 32 (L - 1 - 8 * (L / 8)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, ebx, BitVec.ofNat_toNat, lf_sww, lf_cp_val]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  clear_value w; subst hw
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [lf_inc32 (lf_sww (BitVec.ofNat 32 (L - 1 - 8 * (L / 8)))) 1 _ (by decide) (by omega),
    show L - 1 - 8 * (L / 8) + 1 = L - 8 * (L / 8) by omega]
  sym =>
  kstep 1
  tactic =>
  rename_i u _
  have hu : u = BitVec.ofNat 32 (L - 1 - 8 * (L / 8)) - BitVec.ofNat 32 2 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, lf_sww, lf_cp_val, lf_sw32]
  clear_value u; subst hu
  sym =>
  kstep 1
  tactic =>
  simp only [lf_cp_val]
  rw [lf_jbe32 _ 2 (by decide), show (BitVec.ofNat 32 (L - 1 - 8 * (L / 8))).toNat =
    L - 1 - 8 * (L / 8) by rw [BitVec.toNat_ofNat]; omega]
  have h8 : 8 * (L / 8) < 2 ^ 31 := by omega
  by_cases r3 : L - 1 - 8 * (L / 8) ≤ 2
  · simp only [decide_eq_true r3, ite_True']
    sym => kstep 0; tactic =>
    refine cc_tail pS pD vs wd K N L s0 hrsi hrdi hN hL (8 * (L / 8)) (by omega) (by omega) hrbx _
      ?_ ?_ Q hK'
    · exact ⟨h.mem, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8,
        h.lk.r13, h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi, h.rsi⟩
    · simp only [lf_sww]
  simp only [decide_eq_false r3, Bool.false_eq_true, ite_False']
  sym => kstep 0; tactic =>
  refine c8_step pS pD vs wd K N L s0 hrsi hrdi hN hL (8 * (L / 8)) (by omega) (by omega) _
    ?_ ?_ ?_ ?_ Q fun s' h' h9 => ?_
  · exact ⟨h.mem, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8,
      h.lk.r13, h.lk.r14, h.lk.r15, h.lk.df⟩, h.rdi, h.rsi⟩
  · exact lf_sw _ (by omega)
  · simp only [lf_sww]
  · simp only [lf_sww]
  by_cases r4 : L = 8 * (L / 8) + 4
  · rw [if_pos r4]
    have hm := h'.mem
    rw [← r4] at hm
    exact hK' _ ⟨hm, h'.lk, h'.rdi⟩
  · rw [if_neg r4]
    exact cc_tail pS pD vs wd K N L s0 hrsi hrdi hN hL (8 * (L / 8) + 4) (by omega) (by omega) hrbx
      s' h' h9 Q hK'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The vector path (493 to 540), `3 ≤ L - 1`: through `L4039c8` (655) to the 8-byte step if
`L - 1 ≤ 6`, else the 16-byte loop and `cc_r`. -/
theorem cc_q (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (hN : N < 2 ^ 31) (hL4 : 4 ≤ L) (hL : L ≤ N) (s : MachineData)
    (hrsi : s.regs.rsi.toBitVec = pS) (hrdi : s.regs.rdi.toBitVec = pD)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (L - 1))
    (hm : s.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD wd N ⋆ K)) (Q : MachineState → Prop)
    (hK : ∀ s', CCPost pS pD vs wd K N s L s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 540⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 493⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have hm0 : s.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd 0) N ⋆ K) := by
    rw [lcp_zero]; exact hm
  have ebx : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 (L - 1) := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [lf_inc32 hrbx 1 _ (by decide) (by omega), show L - 1 + 1 = L by omega]
  sym =>
  kstep 1
  tactic =>
  rename_i u _
  have hu : u = BitVec.ofNat 32 (L - 1) - BitVec.ofNat 32 6 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, lf_sww, lf_cp_val, ebx]
    rw [hrbx]
  clear_value u; subst hu
  sym =>
  kstep 1
  tactic =>
  simp only [ebx]
  rw [lf_jbe32 _ 6 (by decide), show (BitVec.ofNat 32 (L - 1)).toNat = L - 1 by
    rw [BitVec.toNat_ofNat]; omega]
  by_cases r6 : L - 1 ≤ 6
  · simp only [decide_eq_true r6, ite_True']
    sym => kstep 0; tactic =>
    sym =>
    kstep 3
    tactic =>
    rename_i a _ b _
    have ha : a = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
    have hb : b = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
    clear_value a b; subst ha hb
    sym =>
    kstep 1
    tactic =>
    refine c8_step pS pD vs wd K N L s hrsi hrdi hN hL 0 (by omega) (by omega) _
      ?_ ?_ ?_ ?_ Q fun s' h' h9 => ?_
    · exact ⟨hm0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · rfl
    · simp only [lf_sww]; rfl
    · simp only [lf_sww, Nat.sub_zero]
    by_cases r4 : L = 0 + 4
    · rw [if_pos r4]
      have hm' := h'.mem
      rw [← r4] at hm'
      exact hK' _ ⟨hm', h'.lk, h'.rdi⟩
    · rw [if_neg r4]
      exact cc_tail pS pD vs wd K N L s hrsi hrdi hN hL (0 + 4) (by omega) (by omega) hrbx
        s' h' h9 Q hK'
  simp only [decide_eq_false r6, Bool.false_eq_true, ite_False']
  have hL' := cq_loop pS pD vs wd K N L s hrsi hrdi hN hL
    ⟨BitVec.setWidth 64 (BitVec.ofNat 32 L)⟩ Q (fun s' h' hr => cc_r pS pD vs wd K N L s hrsi hrdi
      hN (by omega) hL hrbx s' h' (by rw [hr]; exact lf_sww _) Q hK') (L / 8 - 0) 0 rfl (by omega)
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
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
  refine hL' _ ⟨hm0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ ?_ ?_ rfl
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.xor_self]
    rfl
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, lf_sww]
    have esh : ((BitVec.ofNat 32 L).ushiftRight 3).toNat = L / 8 := by
      show ((BitVec.ofNat 32 L) >>> 3).toNat = L / 8
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega

end C

end Track4.Sp.Search.Firstpath
