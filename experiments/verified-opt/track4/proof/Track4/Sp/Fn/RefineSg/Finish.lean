import Track4.Sp.Fn.RefineSg.Epi

/-!
# `refine_sg`'s end: `L40b518` (directive 692) to `ret`

`*code = CLEANUP(MASH(longcode, *numcells))`: slot `0x28` holds `longcode xor 0x6b1d`, `eax`
`*numcells`; `lea`, `and $0x7fff` (MASH), then `% 077777` by gcc's multiply-high (`imul` by
`0x8001000200040009`, `sar $14`, `shl $15`, two `sub`s), and the epilogue (`epi_prog`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch

/-! ## The arithmetic -/

/-- MASH from the 64-bit slot and the low 32 bits of `rax`. -/
theorem sg_mash_bits (lc nc : Nat) (a : BitVec 64) (ha : a.setWidth 32 = BitVec.ofNat 32 nc) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (lc ^^^ 27421) + a) &&& 32767#32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc nc) := by
  have ha' : a.toNat % 2 ^ 32 = nc % 2 ^ 32 := by
    have := congrArg BitVec.toNat ha; simpa using this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    Hex.GraphIso.Nauty.mash]
  rw [show ((32767 : Nat) % 2 ^ 32) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  generalize lc ^^^ 27421 = x at *
  omega

theorem sg_hiPartI (v : Int) : v % 2^128 / 2^64 % 2^64 = v / 2^64 % 2^64 := by
  omega

theorem sg_hi_part (v : Int) :
    BitVec.ofNat 64 ((BitVec.ofInt 128 v).toNat >>> 64) = BitVec.ofInt 64 (v / 2^64) := by
  have h := sg_hiPartI v
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h0 : 0 ≤ v % ((2 ^ 128 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  have h1 : 0 ≤ v / 2 ^ 64 % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  omega

theorem sg_hi_add (C : Nat) :
    BitVec.ofNat 64 ((BitVec.ofInt 128 ((C : Int) * -9223090553287868407)).toNat >>> 64) +
      BitVec.ofNat 64 C = BitVec.ofNat 64 (C * 9223653520421683209 / 2^64) := by
  rw [sg_hi_part, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast]
  congr 1
  rw [Int.natCast_ediv, Int.natCast_mul, show ((2 ^ 64 : Nat) : Int) = 2 ^ 64 from rfl,
    show ((9223653520421683209 : Nat) : Int) = -9223090553287868407 + 1 * 2 ^ 64 from rfl,
    Int.mul_add, ← Int.mul_assoc, Int.add_mul_ediv_right _ _ (by decide), Int.mul_one]

theorem sg_magic15 (C : Nat) (h : C < 32768) : C * 9223653520421683209 / 2^78 = C / 32767 := by
  omega

/-- The quotient `C / 32767` by multiply-high and `sar $14`. -/
theorem sg_quot (C : Nat) (hC : C < 32768) :
    (BitVec.ofNat 64 ((BitVec.ofInt 128 ((C : Int) * -9223090553287868407)).toNat >>> 64) +
      BitVec.ofNat 64 C).sshiftRight 14 = BitVec.ofNat 64 (C / 32767) := by
  rw [sg_hi_add C]
  have hy : C * 9223653520421683209 / 2^64 < 2^63 := by omega
  rw [BitVec.sshiftRight_eq_of_msb_false (by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : C * 9223653520421683209 / 2^64 < 2^64),
    Nat.div_div_eq_div_mul, sg_magic15 C hC]
  omega

theorem sg_mash_lt15 (l i : Nat) : Hex.GraphIso.Nauty.mash l i < 32768 := by
  unfold Hex.GraphIso.Nauty.mash
  have := Nat.and_le_right (n := (l ^^^ 27421) + i) (m := 32767)
  omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 1000000 in
/-- `L40b518` to `ret`, in `refineSgProg`. -/
theorem finish_prog (t : MachineData) (P : RP) (V : BV) (s : MachineData) (lc nc : Nat)
    (hr : P.r = t.regs.rsp.toBitVec) (hsv : Saved t V.fr)
    (hrsp : s.regs.rsp.toBitVec = P.r - 184#64) (hdf : s.df = false)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hm : s.dmem =⋆ Body P V)
    (hlc : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 (lc ^^^ 0x6b1d))
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 nc) :
    Eventually (step1 refineSgProg.toExecutable)
      (Done t P V (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash lc nc)))
      ⟨s, refineSgProg.toExecutable.addrOf 692⟩ := by
  obtain ⟨F, hF⟩ := fr_load hm .s28
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  rename_i c _
  have hc : c = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc nc) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, RSF.width,
      ofInt_ofBytes_toBytes 64 8 rfl, hlc, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_u64,
      Int.natCast_one, Int.mul_one, ofInt_disp_zero, BitVec.add_zero]
    exact sg_mash_bits lc nc s.regs.rax.toBitVec hrax
  clear_value c
  subst hc
  sym =>
  kstep 1
  tactic =>
  rename_i a v s' _ _ _ _ low cf
  have hs1 : s'.dmem = s.dmem := by simp only [s']; split <;> rfl
  have hs2 : s'.rom = s.rom := by simp only [s']; split <;> rfl
  have hs3 : s'.df = s.df := by simp only [s']; split <;> rfl
  have hs4 : s'.regs.rsp = s.regs.rsp := by simp only [s']; split <;> rfl
  have hC := sg_mash_lt15 lc nc
  have ha : a.toInt = (Hex.GraphIso.Nauty.mash lc nc : Int) := by
    simp only [a, ofNat_toNat_shr0, BitVec.setWidth_eq, ofNat_toNat_bv]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hs5 : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc nc) := by
    simp only [s']; split
    · contradiction
    · dsimp only
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  have hs6 : s'.regs.rdx.toBitVec = BitVec.ofNat 64 ((BitVec.ofInt 128
      ((Hex.GraphIso.Nauty.mash lc nc : Int) * -9223090553287868407)).toNat >>> 64) := by
    simp only [s']; split
    · contradiction
    · dsimp only
      rw [BitVec.setWidth_eq, show v = (Hex.GraphIso.Nauty.mash lc nc : Int) * -9223090553287868407
        by simp only [v, ha]]
  clear_value s'
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 14 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 15 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i v1 _ v2 _
  have hq := sg_quot _ hC
  have hv2 : v2 = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc nc % 32767) := by
    simp (config := { zetaDelta := true }) only [v1, hs5, hs6, ofNat_toNat_shr0,
      BitVec.setWidth_eq, ofNat_toNat_bv, Int.natCast_one, Int.mul_one, BitVec.ofInt_toInt,
      ofInt_disp_zero, BitVec.add_zero]
    rw [hq]
    generalize Hex.GraphIso.Nauty.mash lc nc = C at hC ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  clear_value v2
  subst hv2
  refine epi_prog t P V _ _ hr hsv ?_ (by rw [hs3]; exact hdf) ⟨by rw [hs2]; exact hrom.1, hs1 ▸ hrom.2⟩
    (hs1 ▸ hm) ?_
  · show s'.regs.rsp.toBitVec = _
    rw [hs4, hrsp]
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 _)).setWidth 32 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Hex.GraphIso.Nauty.cleanup]
    omega

end

/-- **`L40b518` to `ret`** in the sparse program. -/
theorem segFinish : SegFinish := by
  intro t P st V s hF hE
  exact xfer (fun _ => Done t P V (Hex.GraphIso.Nauty.cleanup
      (Hex.GraphIso.Nauty.mash st.longcode st.numcells))) 692 (by omega) s fun {_} _ =>
    finish_prog t P V s st.longcode st.numcells hF.r hE.at_.fr.saved hE.at_.mach.rsp
      hE.at_.mach.df hE.at_.mach.rom hE.at_.mem hE.code hE.rax

end Track4.Sp.Fn.RefineSg
