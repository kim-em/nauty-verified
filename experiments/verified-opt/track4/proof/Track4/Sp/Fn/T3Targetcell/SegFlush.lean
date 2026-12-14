import Track4.Sp.Fn.T3Targetcell.SegST3Lib

/-!
# `SegFlush`: `.Lsc_flush` (`HITS[cur] += run`) to `.Lsc_K0` (agent ST3)
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g64 cond_l64 cond_le64 cond_z64
  cond_g32 cond_ge32 cond_l32 toInt_ofNat64 toInt_ofNat32 ofInt_ofBytes_toBytes setWidth32_ofNat
  ofNat64_add_one gen_status THide)

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg]

set_option maxHeartbeats 1000000 in
/-- **`.Lsc_flush`**: `SegFlush`. -/
theorem segFlush_ok : SegFlush := by
  intro t P s fr d nnt i mx best ep tl hc cur run w3 hP hA hM hc0 hc1 hnn
  have hcn : cur.toNat < P.c3 := by have := hP.c3; omega
  have hn := hP.nlt
  have ea : cellAddr 4 P.w3 cur.toNat = d.regs.r9.toBitVec + BitVec.ofInt 64 (d.regs.rbp.toBitVec.toInt * ((4 : Nat) : Int)) := by
    rw [hM.c.r9, hM.rbp, st3_ofInt_nat hc0, st3_addr4 _ _ (by omega)]
  obtain ⟨F, h1⟩ := w3_load hA.mem hcn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    exact ea
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact ea
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [← ea]
  have hv : (BitVec.setWidth 32 d.regs.r11.toBitVec +
      BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (w3 cur.toNat)))).toInt =
      i32 (w3 cur.toNat + (run : Int)) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hM.r11, setWidth32_ofNat, i32, BitVec.ofInt_add,
      BitVec.ofInt_natCast, BitVec.add_comm]
  rw [hv]
  have hm1 := w3_store hA.mem hcn (i32 (w3 cur.toNat + (run : Int)))
  exact .done _ ⟨rfl, ⟨hA.rsp, hA.df, hA.rom, hm1, hA.fix⟩, hM.c.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, hM.rbx⟩
end

end Track3.SpTargetcell
