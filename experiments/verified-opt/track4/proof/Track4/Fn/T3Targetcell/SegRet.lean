import Track4.Fn.T3Targetcell.Segs

/-!
# `SegRet`: `t3_targetcell`'s epilogue (`.Ltc_ret` to the `ret`) (agent KD)

`addq $72, %rsp; popq %r15; popq %r14; popq %r13; popq %r12; popq %rbp; popq %rbx; ret`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq ofInt_ofBytes_toBytes)

variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
/-- **`SegRet`** proved. -/
theorem segRet_ok : SegRet := by
  intro t P s fr d res ha hres
  have g1 := fr_load ha.mem .r15
  have g2 := fr_load ha.mem .r14
  have g3 := fr_load ha.mem .r13
  have g4 := fr_load ha.mem .r12
  have g5 := fr_load ha.mem .rbp
  have g6 := fr_load ha.mem .rbx
  obtain ⟨F7, g7⟩ := ret_load ha.mem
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
  refine .done _ ⟨?_, ?_, ha.df, ha.rom, ?_, ?_, ⟨s, fr, ha.mem⟩⟩
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [ha.rsp]; bv_omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt64.toBitVec_inj.mp <;>
      simp [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.rbx, ha.fix.rbp, ha.fix.r12, ha.fix.r13,
        ha.fix.r14, ha.fix.r15]
  · exact hres

end Track3.Targetcell
