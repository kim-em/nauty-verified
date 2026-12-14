import Track4.Sp.Fn.T3Targetcell.ST1Lib

/-!
# `t3s_targetcell`: the prologue (`.Lsc_B` to `.Lsc_S`, `SegPro`) (agent ST1)

Six pushes (`rbx rbp r12 r13 r14 r15` into the slots `5 .. 0`), the register set-up of the scan
and `i = nnt = 0`. As the dense iteration's `SegSPro.lean` (agent KA).
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)
open Track3.SpTargetcell.ST1

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg]

set_option maxHeartbeats 4000000 in
/-- **The prologue**: `SegPro`. -/
theorem segPro_ok : SegPro := by
  intro t P s fr d hP hA hE
  have hm0 := hA.mem
  have hr' : d.regs.rsp.toBitVec = P.r := hA.rsp
  have hn := hP.nlt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm0 (j := 5) (by decide)).choose_spec ?_
    tsimp; rw [hr']; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine st1_gen_body _ _ (Track3.Refine.store_eq (fr_store hm0 (j := 5) (by decide) _)
    (by rw [hr']; simp only [cellAddr]; all_goals bv_omega)) fun m1 hm1 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 (j := 4) (by decide)).choose_spec ?_
    tsimp; rw [hr']; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine st1_gen_body _ _ (Track3.Refine.store_eq (fr_store hm1 (j := 4) (by decide) _)
    (by rw [hr']; simp only [cellAddr]; all_goals bv_omega)) fun m2 hm2 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2 (j := 3) (by decide)).choose_spec ?_
    tsimp; rw [hr']; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine st1_gen_body _ _ (Track3.Refine.store_eq (fr_store hm2 (j := 3) (by decide) _)
    (by rw [hr']; simp only [cellAddr]; all_goals bv_omega)) fun m3 hm3 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm3 (j := 2) (by decide)).choose_spec ?_
    tsimp; rw [hr']; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine st1_gen_body _ _ (Track3.Refine.store_eq (fr_store hm3 (j := 2) (by decide) _)
    (by rw [hr']; simp only [cellAddr]; all_goals bv_omega)) fun m4 hm4 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm4 (j := 1) (by decide)).choose_spec ?_
    tsimp; rw [hr']; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine st1_gen_body _ _ (Track3.Refine.store_eq (fr_store hm4 (j := 1) (by decide) _)
    (by rw [hr']; simp only [cellAddr]; all_goals bv_omega)) fun m5 hm5 => ?_
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm5 (j := 0) (by decide)).choose_spec ?_
    tsimp; rw [hr']; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine st1_gen_body _ _ (Track3.Refine.store_eq (fr_store hm5 (j := 0) (by decide) _)
    (by rw [hr']; simp only [cellAddr]; all_goals bv_omega)) fun m6 hm6 => ?_
  sym =>
  kstep 4
  tactic =>
  obtain ⟨Fw1, hw1⟩ := sn_w1_load hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw1 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ptr_val]
  obtain ⟨Fw2, hw2⟩ := sn_w2_load hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw2 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ptr_val]
  obtain ⟨Fw4, hw4⟩ := sn_w4_load hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw4 ?_
    tsimp; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ptr_val]
  sym => kstep 1; tactic =>
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 1 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af
  rw [hE.rax, shr_ofNat _ (by omega)]
  sym => kstep 1; tactic =>
  sym => kstep 2; tactic =>
  rename_i vx _ vy _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  have hvy : vy = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx vy; subst hvx hvy
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hA.saved
  refine .done _ ⟨rfl, _, ⟨?_, hA.df, hA.rom, hm6, ?_⟩,
    ⟨hE.rdi, hE.rsi, hE.rdx, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
  · tsimp; rw [hr']; bv_omega
  · constructor <;> simp [upd, s1, s2, s3, s4, s5, s6]
  · tsimp
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, hE.rcx]
  · tsimp; rw [Track3.Refine.idx_addrK 4 _ (by omega)]
  · simp
  · simp

end

end Track3.SpTargetcell
