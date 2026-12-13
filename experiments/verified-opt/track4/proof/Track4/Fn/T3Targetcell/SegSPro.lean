import Track4.Fn.T3Targetcell.SegHLib

/-!
# `t3_targetcell`: the prologue (`.Ltc_Sentry` to `.Ltc_S`, `SegPro`) (agent KA)
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)
open Track3.Targetcell.KA

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 4000000 in
/-- **The prologue**: `SegPro`. -/
theorem segPro_ok : SegPro := by
  intro t P s fr d hP hA hE
  have hm := hA.mem
  have hr' : d.regs.rsp.toBitVec = P.r := hA.rsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .rbx) ?_
    tsimp; rw [hr']; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm .rbx (by rw [hr']; simp only [SF.off]; bv_omega) _) fun m1 hm1 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .rbp) ?_
    tsimp; rw [hr']; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm1 .rbp (by rw [hr']; simp only [SF.off]; bv_omega) _) fun m2 hm2 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2 .r12) ?_
    tsimp; rw [hr']; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm2 .r12 (by rw [hr']; simp only [SF.off]; bv_omega) _) fun m3 hm3 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm3 .r13) ?_
    tsimp; rw [hr']; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm3 .r13 (by rw [hr']; simp only [SF.off]; bv_omega) _) fun m4 hm4 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm4 .r14) ?_
    tsimp; rw [hr']; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm4 .r14 (by rw [hr']; simp only [SF.off]; bv_omega) _) fun m5 hm5 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm5 .r15) ?_
    tsimp; rw [hr']; simp only [SF.off]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm5 .r15 (by rw [hr']; simp only [SF.off]; bv_omega) _) fun m6 hm6 => ?_
  sym =>
  kstep 1
  tactic =>
  rename_i vsp _
  have hsp : vsp = P.r - 120#64 := by
    simp only [vsp, Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero]; rw [hr']; bv_omega
  clear_value vsp
  subst hsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm6 .g) ?_
    tsimp; exact slot_eq0 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm6 .g (slot_eq0 rfl) _) fun m7 hm7 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm7 .m) ?_
    tsimp; exact slot_eq rfl .m rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm7 .m (slot_eq rfl .m (k := 8) rfl) _) fun m8 hm8 => ?_
  have hc15 : BitVec.setWidth 64 (BitVec.ofNat 32 d.regs.rcx.toNat) = BitVec.ofNat 64 P.level := by
    rw [Track3.Refine.ofNat32_toNat, hE.rcx]
    apply BitVec.eq_of_toNat_eq; simp; have := hP.levlt; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hc15]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm8 .lev) ?_
    tsimp; exact slot_eq rfl .lev rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm8 .lev (slot_eq rfl .lev (k := 16) rfl) _) fun m9 hm9 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm9 .lab) ?_
    tsimp; exact slot_eq rfl .lab rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm9 .lab (slot_eq rfl .lab (k := 24) rfl) _) fun m10 hm10 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm10 .ptn) ?_
    tsimp; exact slot_eq rfl .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm10 .ptn (slot_eq rfl .ptn (k := 32) rfl) _) fun m11 hm11 => ?_
  obtain ⟨F12, h12⟩ := ngW_load hm11
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h12 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ptr_val]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm11 .wp) ?_
    tsimp; exact slot_eq rfl .wp rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm11 .wp (slot_eq rfl .wp (k := 40) rfl) _) fun m12 hm12 => ?_
  obtain ⟨F13, h13⟩ := ngS_load hm12
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h13 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ptr_val]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm12 .ws) ?_
    tsimp; exact slot_eq rfl .ws rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm12 .ws (slot_eq rfl .ws (k := 56) rfl) _) fun m13 hm13 => ?_
  obtain ⟨F14, h14⟩ := ngB_load hm13
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h14 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ptr_val]
  sym =>
  kstep 5
  tactic =>
  rename_i vx _ vy _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  have hvy : vy = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx vy; subst hvx hvy
  have hM63 : P.M < 2^63 := by have := hP.Mlt; omega
  have hl63 : P.level < 2^63 := by have := hP.levlt; omega
  have hW : P.pW.toInt = ((P.pW.toNat : Nat) : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by have := hP.bW; omega)
  have hS : P.pS.toInt = ((P.pS.toNat : Nat) : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by have := hP.bS; omega)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hA.saved
  refine .done _ ⟨rfl, _, ⟨rfl, hA.df, hA.rom, hm13, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩⟩
  · constructor <;> simp [setF, Track3.Refine.toInt_ofNat64 hM63, Track3.Refine.toInt_ofNat64 hl63,
      hE.rdi, hE.r10, hE.rsi, hE.rdx, hW, hS, s1, s2, s3, s4, s5, s6]
  · simp
  · simp
  · exact hE.rax
  · exact hE.rdx
  · exact hE.rcx
  · exact hE.rsi

end

end Track3.Targetcell
