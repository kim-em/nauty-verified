import Track4.Fn.T3Refine.Segs

/-!
# `.Linit_done`: `longcode = *numcells; hint = 0; maxpos = 0` (`SegInitDone`)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
theorem seg_initDone : SegInitDone := by
  intro t P s fr d ha hT hr8 hnc0 hnc1
  have hnc := nc_load ha.mem
  have hv : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 s.numcells))) =
      BitVec.ofInt 64 s.numcells := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]
    apply BitVec.eq_of_toInt_eq
    rw [toInt_sx32 (by omega) hnc1, BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega
  have hlc : (BitVec.ofInt 64 s.numcells).toInt = (s.numcells.toNat : Int) := by
    rw [BitVec.toInt_ofInt, Int.toNat_of_nonneg hnc0, Int.bmod_def]; split <;> omega
  sym =>
  kstep 1
  case h_mem => tactic => exact at_eq hnc (by tsimp; rw [hr8])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .lc) ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hlc]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load (fr_store' ha.mem ha.rsp .lc (k := 8) rfl _) .hint) ?_
    tsimp; exact slot_eq ha.rsp .hint rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load (fr_store' (fr_store' ha.mem ha.rsp .lc (k := 8) rfl _) ha.rsp .hint
      (k := 16) rfl _) .maxpos) ?_
    tsimp; exact slot_eq ha.rsp .maxpos rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine .done _ ⟨rfl, setF (setF (setF fr .lc (s.numcells.toNat : Int)) .hint 0) .maxpos (0#64).toInt,
    ⟨ha.rsp, ha.df, ha.rom, ?_, ((ha.fix.set .lc rfl _).set .hint rfl _).set .maxpos rfl _⟩,
    ⟨by simp [setF], by simp [setF], by simp [setF]⟩, hT.congr rfl rfl rfl rfl rfl⟩
  rw [body_locals]
  exact fr_store' (fr_store' (fr_store' ha.mem ha.rsp .lc (k := 8) rfl _) ha.rsp .hint
      (k := 16) rfl _) ha.rsp .maxpos (k := 24) rfl _

end Track3.Refine
