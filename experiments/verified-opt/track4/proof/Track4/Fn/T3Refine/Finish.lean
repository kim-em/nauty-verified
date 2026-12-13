import Track4.Fn.T3Refine.Segs

/-!
# `.Ln_done` (Map T back) and `.Lfinish` (code, epilogue, `ret`): `SegNDone`, `SegFinish`
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

theorem cleanup_bv (m : Nat) (hm : m < 2^15) :
    (if (BitVec.ofNat 32 m - 32767#32 == BitVec.zero 32) = true then 0#32 else BitVec.ofNat 32 m)
      = BitVec.ofNat 32 (cleanup m) := by
  rw [cond_z32]
  by_cases h : m = 32767
  · subst h; rfl
  · have : BitVec.ofNat 32 m ≠ 32767#32 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, cleanup]
    rw [Nat.mod_eq_of_lt (by omega)]

theorem mash_bv (lc nc : Nat) (hlc : lc < 2^63) (hnc : nc < 2^63) :
    BitVec.ofNat 32 (BitVec.ofNat 64 nc + (BitVec.ofNat 64 lc ^^^ 27421#64)).toNat &&& 32767#32 =
      BitVec.ofNat 32 (mash lc nc) := by
  apply BitVec.eq_of_toNat_eq
  have hx : lc ^^^ 27421 < 2^64 := Nat.xor_lt_two_pow (by omega) (by omega)
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_xor, mash]
  rw [show (32767 : Nat) = 2^15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (2 ^ 15 - 1) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := lc) (by omega), Nat.mod_eq_of_lt (a := nc) (by omega),
    Nat.mod_eq_of_lt (a := 27421) (by omega)]
  generalize lc ^^^ 27421 = x at *
  omega

section
variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
theorem seg_nDone : SegNDone := by
  intro t P s fr d ha hl h12 h14
  have h1 := fr_load ha.mem .ptn
  have h2 := fr_load ha.mem .lev
  have h3 := fr_load ha.mem .n
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp; exact slot_eq ha.rsp .lev rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; exact slot_eq ha.rsp .n rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, fr, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, hl, ?_⟩
  tsimp
  exact ⟨h12, by simp [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.ptn], h14,
    by simp [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.lev],
    by simp [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.n]⟩


set_option maxHeartbeats 1000000 in
theorem seg_finish : SegFinish := by
  intro t P s fr d ha hl hnc0 hnc1 hlc
  have h1 := fr_load ha.mem .pnc
  have h2 := nc_load ha.mem
  have h3 := fr_load ha.mem .lc
  obtain ⟨Fc, h4⟩ := code_arg_load ha.mem
  obtain ⟨bs, hl4, hm4⟩ := Owned.elim (body_get ha.mem 4 (by decide))
  have hnv : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 s.numcells))) =
      BitVec.ofNat 64 s.numcells.toNat := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]
    apply BitVec.eq_of_toInt_eq
    rw [toInt_sx32 (by omega) hnc1, toInt_ofNat64 (by omega), Int.toNat_of_nonneg hnc0]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq0 ha.rsp
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.pnc, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hl.lc, hnv]
  sym =>
  kstep 3
  tactic =>
  tsimp
  rename_i x1 _ x2 _ x3 _
  have hx3 : x3 = BitVec.ofNat 32 (mash s.longcode s.numcells.toNat) := by
    simp only [x3, x2, x1, Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero, BitVec.ofInt_natCast]
    exact mash_bv _ _ (by omega) (by omega)
  clear_value x1 x2 x3
  subst hx3
  sym =>
  kstep 3
  tactic =>
  rename_i y1 _ y2 _ y3 st y4
  have hy : y4 = BitVec.ofNat 32 (cleanup (mash s.longcode s.numcells.toNat)) := by
    simp only [y4, y3, y2]
    have hE := mash_bv s.longcode s.numcells.toNat (by omega) (by omega)
    rw [BitVec.ofNat_toNat] at hE
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.xor_self, BitVec.ofInt_natCast, hE,
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]
    exact cleanup_bv _ (Nat.and_lt_two_pow _ (show 32767 < 2^15 by omega))
  clear_value y1 y2 y3 y4
  subst hy
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    tsimp; rw [ha.rsp, show BitVec.ofInt 64 (Int64.toInt 200) = 200#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm4 ?_
    tsimp
  case h_len => exact hl4
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  have hcv : (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.ofNat 32 (cleanup (mash s.longcode s.numcells.toNat))))).toInt =
      ((cleanup (mash s.longcode s.numcells.toNat) : Nat) : Int) := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, toInt_ofNat32]
    have : cleanup (mash s.longcode s.numcells.toNat) < 32767 := Nat.mod_lt _ (by omega)
    omega
  rw [hcv]
  have hF := code_store ha.mem ((cleanup (mash s.longcode s.numcells.toNat) : Nat) : Int)
  generalize Mem.storeInt d.dmem P.pcode 4 _ = m1 at hF ⊢
  have g1 := frF_load hF .r15
  have g2 := frF_load hF .r14
  have g3 := frF_load hF .r13
  have g4 := frF_load hF .r12
  have g5 := frF_load hF .rbp
  have g6 := frF_load hF .rbx
  have g7 := retF_load hF
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g1 ?_
    tsimp; rw [ha.rsp]; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g2 ?_
    tsimp; rw [ha.rsp]; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g3 ?_
    tsimp; rw [ha.rsp]; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g4 ?_
    tsimp; rw [ha.rsp]; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g5 ?_
    tsimp; rw [ha.rsp]; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g6 ?_
    tsimp; rw [ha.rsp]; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g7 ?_
    tsimp; rw [ha.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨?_, ?_, ha.df, ha.rom, ?_, ⟨fr, hF⟩⟩
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [ha.rsp]; bv_omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt64.toBitVec_inj.mp <;>
      simp [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.rbx, ha.fix.rbp, ha.fix.r12, ha.fix.r13,
        ha.fix.r14, ha.fix.r15]

end

end Track3.Refine
