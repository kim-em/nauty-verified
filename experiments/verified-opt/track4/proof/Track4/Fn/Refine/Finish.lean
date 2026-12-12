import Track4.Fn.Refine.State

/-!
# `refine`'s end: `L40871a` to `ret`

`longcode = MASH(longcode, *numcells)` (`rax` holds `*numcells`), `*code = CLEANUP(longcode)`
(`% 077777` by gcc's multiply-high: `imul` by `0x8001000200040009`, `sar $14`), and the
epilogue.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)

/-! ## Memory at the end -/

/-- The body with `*code` written. -/
def FinM (P : RP) (V : BV) (v : Int) : Mem 64 → Prop :=
  Owned 32 (P.r - 280#64) ⋆ ((frameR P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆
    (cell 4 P.pcode v ⋆ Data P V)))

theorem body_eq (P : RP) (V : BV) : Body P V = Owned 32 (P.r - 280#64) ⋆ ((frameR P.r).At V.fr ⋆
    (RetCell P.ra P.r ⋆ (Owned 4 P.pcode ⋆ Data P V))) := rfl

/-- The pointer `code` among the stack arguments (`rsp + 0x108` in the body). -/
theorem code_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr P.pcode)).At (P.r + 16#64)) ⋆ F := by
  have h14 := body_get h 14 (by decide)
  refine ⟨cell 8 (P.r + 8#64) (ptr P.pact) ⋆ StackInt (P.r + 24#64) P.M ⋆
    StackInt (P.r + 32#64) P.n ⋆ rest P V 14, ?_⟩
  have e : (items P V)[14]'(by simp [items]) = StackArgs P.r P.pact P.pcode P.M P.n := rfl
  rw [e, StackArgs] at h14
  have e2 : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 14 =
      cell 8 (P.r + 16#64) (ptr P.pcode) ⋆ (cell 8 (P.r + 8#64) (ptr P.pact) ⋆
        StackInt (P.r + 24#64) P.M ⋆ StackInt (P.r + 32#64) P.n ⋆ rest P V 14) := by
    ac_rfl
  rw [e2] at h14; exact h14

/-- The store to `*code`. -/
theorem fin_store {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) {a : BitVec 64}
    (ha : a = P.pcode) (v : Int) : m.storeInt a 4 v =⋆ FinM P V v := by
  subst ha
  rw [body_eq] at h
  have e : Owned 32 (P.r - 280#64) ⋆ ((frameR P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆
      (Owned 4 P.pcode ⋆ Data P V))) = Owned 4 P.pcode ⋆ (Owned 32 (P.r - 280#64) ⋆
      ((frameR P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆ Data P V))) := by ac_rfl
  rw [e] at h
  obtain ⟨bs, hl, h⟩ := Owned.elim h
  have := Mem.storeInt_sep _ 4 _ _ m ⟨h, hl⟩ v
  have e2 : FinM P V v = cell 4 P.pcode v ⋆ (Owned 32 (P.r - 280#64) ⋆
      ((frameR P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆ Data P V))) := by
    unfold FinM; ac_rfl
  rw [e2]; exact this

theorem code_owned {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧ (m =⋆ Eq (bs.At P.pcode) ⋆ F) := by
  have h3 := body_get h 3 (by decide)
  obtain ⟨bs, hl, h⟩ := Owned.elim h3
  exact ⟨bs, _, hl, h⟩

theorem finM_fr_load {m : Mem 64} {P : RP} {V : BV} {v : Int} (h : m =⋆ FinM P V v) (f : RF) :
    m =⋆ Eq ((Int.toBytes f.width (V.fr f)).At (P.r - 248#64 + BitVec.ofNat 64 f.off)) ⋆
      ((frameR P.r).rest V.fr f ⋆ (Owned 32 (P.r - 280#64) ⋆ (RetCell P.ra P.r ⋆
        (cell 4 P.pcode v ⋆ Data P V)))) := by
  unfold FinM at h
  rw [sep_comm_l] at h
  exact (frameR P.r).load h f

theorem finM_ret_load {m : Mem 64} {P : RP} {V : BV} {v : Int} (h : m =⋆ FinM P V v) :
    m =⋆ RetCell P.ra P.r ⋆ (Owned 32 (P.r - 280#64) ⋆
      ((frameR P.r).At V.fr ⋆ (cell 4 P.pcode v ⋆ Data P V))) := by
  unfold FinM at h
  have e : Owned 32 (P.r - 280#64) ⋆ ((frameR P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆
      (cell 4 P.pcode v ⋆ Data P V))) = RetCell P.ra P.r ⋆ (Owned 32 (P.r - 280#64) ⋆
      ((frameR P.r).At V.fr ⋆ (cell 4 P.pcode v ⋆ Data P V))) := by ac_rfl
  rw [e] at h
  exact h

theorem ofInt_toInt_bytes8 (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl]; simp

theorem finM_ret {m : Mem 64} {P : RP} {V : BV} {v : Int} (h : m =⋆ FinM P V v) :
    m =⋆ Owned 8 P.r ⋆ (Reserve 280 P.r ⋆ (cell 4 P.pcode v ⋆ Data P V)) := by
  unfold FinM at h
  rw [reserve280]
  have h' : m =⋆ Owned 32 (P.r - 280#64) ⋆ (Owned 248 (P.r - 248#64) ⋆ (Owned 8 P.r ⋆
      (cell 4 P.pcode v ⋆ Data P V))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => owned_of_frame h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h
  have e : Owned 32 (P.r - 280#64) ⋆ (Owned 248 (P.r - 248#64) ⋆ (Owned 8 P.r ⋆
      (cell 4 P.pcode v ⋆ Data P V))) = Owned 8 P.r ⋆ (Owned 32 (P.r - 280#64) ⋆
      Owned 248 (P.r - 248#64) ⋆ (cell 4 P.pcode v ⋆ Data P V)) := by ac_rfl
  rw [e] at h'; exact h'

/-! ## The arithmetic -/

theorem mash_bits (lc nc : Nat) (hlc : lc < 2147483648) (hnc : nc < 2147483648) :
    BitVec.setWidth 32 (BitVec.ofNat 64 nc + (BitVec.ofNat 64 lc ^^^ 27421#64)) &&& 32767#32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc nc) := by
  have hx : lc ^^^ 27421 < 2 ^ 31 := Nat.xor_lt_two_pow (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_ofNat, Hex.GraphIso.Nauty.mash]
  rw [show ((32767 : Nat) % 2 ^ 32) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := lc) (by omega), Nat.mod_eq_of_lt (a := nc) (by omega),
    Nat.mod_eq_of_lt (a := 27421) (by omega)]
  generalize lc ^^^ 27421 = x at *
  omega

/-! `CLEANUP` by multiply-high: `imul` by `0x8001000200040009` (signed), `sar $14`. -/

theorem hiPartI (v : Int) : v % 2^128 / 2^64 % 2^64 = v / 2^64 % 2^64 := by
  omega

theorem hi_part (v : Int) :
    BitVec.ofNat 64 ((BitVec.ofInt 128 v).toNat >>> 64) = BitVec.ofInt 64 (v / 2^64) := by
  have h := hiPartI v
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h0 : 0 ≤ v % ((2 ^ 128 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  have h1 : 0 ≤ v / 2 ^ 64 % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  omega

theorem hi_add (C : Nat) :
    BitVec.ofNat 64 ((BitVec.ofInt 128 ((C : Int) * -9223090553287868407)).toNat >>> 64) +
      BitVec.ofNat 64 C = BitVec.ofNat 64 (C * 9223653520421683209 / 2^64) := by
  rw [hi_part, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast]
  congr 1
  rw [Int.natCast_ediv, Int.natCast_mul, show ((2 ^ 64 : Nat) : Int) = 2 ^ 64 from rfl,
    show ((9223653520421683209 : Nat) : Int) = -9223090553287868407 + 1 * 2 ^ 64 from rfl,
    Int.mul_add, ← Int.mul_assoc, Int.add_mul_ediv_right _ _ (by decide), Int.mul_one]

theorem magic15 (C : Nat) (h : C < 32768) : C * 9223653520421683209 / 2^78 = C / 32767 := by omega

theorem cleanup_bits (C : Nat) (hC : C < 32768) :
    BitVec.ofNat 64 C - (((BitVec.ofNat 64 ((BitVec.ofInt 128 ((C : Int) * -9223090553287868407)).toNat >>> 64) +
      BitVec.ofNat 64 C).sshiftRight 14 <<< 15) - (BitVec.ofNat 64 ((BitVec.ofInt 128
      ((C : Int) * -9223090553287868407)).toNat >>> 64) + BitVec.ofNat 64 C).sshiftRight 14) =
      BitVec.ofNat 64 (C % 32767) := by
  rw [hi_add C]
  have hy : C * 9223653520421683209 / 2^64 < 2^63 := by omega
  have hq : (BitVec.ofNat 64 (C * 9223653520421683209 / 2^64)).sshiftRight 14 =
      BitVec.ofNat 64 (C / 32767) := by
    rw [BitVec.sshiftRight_eq_of_msb_false (by
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : C * 9223653520421683209 / 2^64 < 2^64),
      Nat.div_div_eq_div_mul, magic15 C hC]
    omega
  rw [hq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem mash_lt15 (l i : Nat) : Hex.GraphIso.Nauty.mash l i < 32768 := by
  unfold Hex.GraphIso.Nauty.mash
  have := Nat.and_le_right (n := (l ^^^ 27421) + i) (m := 32767)
  omega

/-- Close a frame-slot address goal after `kaddr` (no wrap-around reasoning: plain `toNat`). -/
macro "faddr" : tactic => `(tactic| (
  simp only [ofNat_toNat_shr0, BitVec.setWidth_eq, RF.off]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega))

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 1000000 in
/-- `L40871a` to `ret`, in `refineProg`. -/
theorem finish_prog (t : MachineData) (P : RP) (V : BV) (s : MachineData) (lc nc : Nat)
    (hr : P.r = t.regs.rsp.toBitVec) (hsv : Saved t V.fr)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hdf : s.df = false) (hrom : s.rom = t.rom)
    (hm : s.dmem =⋆ Body P V)
    (hlc : BitVec.ofInt 64 (V.fr .s50) = BitVec.ofNat 64 lc) (hlc' : lc < 2147483648)
    (hnc : nc < 2147483648)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 nc) :
    Eventually (step1 refineProg.toExecutable)
      (Done t P V (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash lc nc)))
      ⟨s, refineProg.toExecutable.addrOf 656⟩ := by
  obtain ⟨F, hF⟩ := fr_load hm .s50
  obtain ⟨Fc, hFc⟩ := code_load hm
  obtain ⟨bs, Fb, hbl, hbs⟩ := code_owned hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  rename_i c _
  have hc : c = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc nc) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax,
      RF.width, ofInt_ofBytes_toBytes 64 8 rfl, hlc]
    exact mash_bits lc nc hlc' hnc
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
  have hC := mash_lt15 lc nc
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
  simp only [Nat.reduceBEq, Bool.false_eq_true, if_false]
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
  case h_mem => tactic =>
    rw [hs1]; refine at_eq hFc ?_
    kaddr; rw [hs4, hrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i r3 _ c' _
  have hc' : c' = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc nc % 32767) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat_toNat_bv, Int.ofNat_one, Int.mul_one, BitVec.ofInt_toInt, ofInt_disp_zero,
      BitVec.add_zero, hs5, hs6]
    exact cleanup_bits _ (mash_lt15 lc nc)
  clear_value c'
  subst hc'
  sym =>
  kstep 1
  case h_mem => tactic =>
    rw [hs1]; refine at_eq hbs ?_
    kaddr
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store (hs1 ▸ hm) ?_ _) .rbx) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hs4, hrsp]; faddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store (hs1 ▸ hm) ?_ _) .rbp) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hs4, hrsp]; faddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store (hs1 ▸ hm) ?_ _) .r12) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hs4, hrsp]; faddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store (hs1 ▸ hm) ?_ _) .r13) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hs4, hrsp]; faddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store (hs1 ▸ hm) ?_ _) .r14) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hs4, hrsp]; faddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store (hs1 ▸ hm) ?_ _) .r15) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hs4, hrsp]; faddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_ret_load (fin_store (hs1 ▸ hm) ?_ _)) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hs4, hrsp]; faddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hW : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64
      (Hex.GraphIso.Nauty.mash lc nc % 32767)).toNat).toNat).toInt =
      ((Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash lc nc) : Nat) : Int) := by
    have := mash_lt15 lc nc
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Hex.GraphIso.Nauty.cleanup]
    omega
  have hm' := finM_ret (fin_store (hs1 ▸ hm) (a := BitVec.ofNat 64 (BitVec.ofInt 64 (Int.ofBytes
    (Int.toBytes 8 ↑P.pcode.toNat))).toNat + BitVec.ofInt 64 (Int64.toInt 0)) (by
      kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]) (BitVec.ofNat 32
          (BitVec.ofNat 64 (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc nc % 32767)).toNat).toNat).toInt)
  have e : cell 4 P.pcode (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64
      (Hex.GraphIso.Nauty.mash lc nc % 32767)).toNat).toNat).toInt =
      cell 4 P.pcode ((Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash lc nc) : Nat) : Int) := by
    rw [hW]
  rw [e, hr] at hm'
  refine .done _ ?_
  unfold Done
  dsimp only
  refine ⟨?_, ⟨?_, by rw [hs3, hdf], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hm'⟩, by rw [hs2, hrom]⟩
  · rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hs4, hrsp, hr]
    faddr
  · simp only [RF.width, hsv.rbx]; exact ofInt_toInt_bytes8 _
  · simp only [RF.width, hsv.rbp]; exact ofInt_toInt_bytes8 _
  · simp only [RF.width, hsv.r12]; exact ofInt_toInt_bytes8 _
  · simp only [RF.width, hsv.r13]; exact ofInt_toInt_bytes8 _
  · simp only [RF.width, hsv.r14]; exact ofInt_toInt_bytes8 _
  · simp only [RF.width, hsv.r15]; exact ofInt_toInt_bytes8 _

end

/-- **`L40871a` to `ret`** in the dense program. -/
theorem segFinish : SegFinish := by
  intro t P ctx V s lc nc hF hA hlc hlc' hnc hrax
  exact xfer (fun _ => Done t P V (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash lc nc)))
    656 (by omega) s fun {_} => finish_prog t P V s lc nc hF.r hA.fr.saved hA.mach.rsp hA.mach.df
      hA.mach.rom hA.mem hlc hlc' hnc hrax

end Track4.Fn.RefineP
