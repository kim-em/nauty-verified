import Track4.Fn.T3Refine.Segs

/-!
# The prologue after the guard (pushes, frame set-up, `count[0] = n`): `SegPro`
-/

namespace Track3.Refine
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 4000000 in
/-- **The prologue**: `SegPro`. -/
theorem seg_pro : SegPro := by
  intro t P s fr d hP ha hr hdf hdi hsi hdx hcx hr8 hr9 hm
  have hr' : d.regs.rsp.toBitVec = P.r := by rw [ha.rsp, hr]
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
  have hsp : vsp = P.r - 184#64 := by
    simp only [vsp, Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero]; rw [hr']; bv_omega
  clear_value vsp
  subst hsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm6 .pnc) ?_
    tsimp; exact slot_eq0 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm6 .pnc (slot_eq0 rfl) _) fun m7 hm7 => ?_
  obtain ⟨F8, h8⟩ := vM_load hm7
  have hvM : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 P.vM.toInt))) =
      BitVec.ofNat 64 P.M := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, ofInt32_toInt, hP.vM, signExtend_ofNat32 (by have := hP.Mlt; omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h8 ?_
    tsimp; rw [show BitVec.ofInt 64 (Int64.toInt 208) = 208#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hvM]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm7 .m) ?_
    tsimp; exact slot_eq rfl .m rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm7 .m (slot_eq rfl .m (k := 32) rfl) _) fun m8 hm8 => ?_
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by
    simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, show ((3 : Nat) == 0) = false from rfl,
    show ((3 : Nat) == 1) = false from rfl, show (3 : Nat) < 64 from by decide,
    Bool.false_eq_true, ↓reduceIte]
  have hsh : BitVec.ofNat 64 P.M <<< 3 = BitVec.ofNat 64 (8 * P.M) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; have := hP.Mlt; omega
  simp only [hsh]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm8 .stride) ?_
    tsimp; exact slot_eq rfl .stride rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm8 .stride (slot_eq rfl .stride (k := 40) rfl) _) fun m9 hm9 => ?_
  have hpt : ∀ p : BitVec 64, BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (p.toNat : Int))) = p := by
    intro p; rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨F10, h10⟩ := ngS_load hm9
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm9 .ws) ?_
    tsimp; exact slot_eq rfl .ws rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm9 .ws (slot_eq rfl .ws (k := 48) rfl) _) fun m10 hm10 => ?_
  obtain ⟨F11, h11⟩ := ngB_load hm10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h11 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm10 .bucket) ?_
    tsimp; exact slot_eq rfl .bucket rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm10 .bucket (slot_eq rfl .bucket (k := 56) rfl) _) fun m11 hm11 => ?_
  obtain ⟨F12, h12⟩ := ngW_load hm11
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h12 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm11 .wp) ?_
    tsimp; exact slot_eq rfl .wp rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm11 .wp (slot_eq rfl .wp (k := 64) rfl) _) fun m12 hm12 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm12 .g) ?_
    tsimp; exact slot_eq rfl .g rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm12 .g (slot_eq rfl .g (k := 72) rfl) _) fun m13 hm13 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm13 .ptn) ?_
    tsimp; exact slot_eq rfl .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm13 .ptn (slot_eq rfl .ptn (k := 80) rfl) _) fun m14 hm14 => ?_
  have hc15 : BitVec.setWidth 64 (BitVec.ofNat 32 d.regs.rcx.toNat) = BitVec.ofNat 64 P.level := by
    rw [ofNat32_toNat, ha.rcx, hcx]
    apply BitVec.eq_of_toNat_eq; simp; have := hP.levlt; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hc15]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm14 .lev) ?_
    tsimp; exact slot_eq rfl .lev rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm14 .lev (slot_eq rfl .lev (k := 88) rfl) _) fun m15 hm15 => ?_
  obtain ⟨F16, h16⟩ := vN_load hm15
  have hvN : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 P.vN.toInt))) =
      BitVec.ofNat 64 P.n := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, ofInt32_toInt, hP.vN, signExtend_ofNat32 (by have := hP.nlt; omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h16 ?_
    tsimp; rw [show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hvN]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm15 .n) ?_
    tsimp; exact slot_eq rfl .n rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store_eq hm15 .n (slot_eq rfl .n (k := 96) rfl) _) fun m16 hm16 => ?_
  have hn0 : 0 < P.n := hP.n0
  obtain ⟨F17, h17⟩ := count_load hm16 hn0
  have hr9 : d.regs.r9.toBitVec = P.pcnt := by rw [ha.r9, hr9]
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq h17 ?_
    tsimp; rw [hr9]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  have hv : (BitVec.setWidth 32 (BitVec.ofNat 64 P.n)).toInt = (P.n : Int) := by
    rw [setWidth32_ofNat, toInt_ofNat32 (by have := hP.nlt; omega)]
  rw [hv]
  refine gen_body _ _ (store_eq (count_store hm16 hn0 (P.n : Int)) (by rw [hr9]; simp [cellAddr]))
    fun m17 hm17 => ?_
  sym =>
  kstep 2
  tactic =>
  rename_i vx _ vy _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  have hvy : vy = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx vy; subst hvx hvy
  have hM63 : P.M < 2^63 := by have := hP.Mlt; omega
  have hM8 : 8 * P.M < 2^63 := by have := hP.Mlt; omega
  have hn63 : P.n < 2^63 := by have := hP.nlt; omega
  have hl63 : P.level < 2^63 := by have := hP.levlt; omega
  refine .done _ ⟨rfl, _, ⟨rfl, by rw [ha.df, hdf], ha.rom, hm17, ?_⟩, ⟨?_, ?_, ?_, rfl, rfl⟩, rfl, rfl, ?_⟩
  · constructor <;> simp [setF, toInt_ofNat64 hM63, toInt_ofNat64 hM8, toInt_ofNat64 hn63,
      toInt_ofNat64 hl63, ha.r8, hr8, ha.rdi, hdi, ha.rdx, hdx, ha.r15, ha.r14, ha.r13, ha.r12,
      ha.rbp, ha.rbx]
  · show d.regs.rsi.toBitVec = P.pl; rw [ha.rsi, hsi]
  · show d.regs.rdx.toBitVec = P.pp; rw [ha.rdx, hdx]
  · exact hr9
  · show d.regs.r8.toBitVec = P.pnc; rw [ha.r8, hr8]

end Track3.Refine
