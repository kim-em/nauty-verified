import Track4.Fn.T3Targetcell.SegRLib

/-!
# `SegRstore`: `bucket[v2] = c2; ++v2` (KB)
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq store_eq idx_addrK)

variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
/-- **`.Ltc_R_store`** (`SegRstore`). -/
theorem segRstore_ok : SegRstore := by
  intro t P s fr d nnt v2 c2 hF ha hR hdx hv hn h0 h1
  have hnl := hF.nlt
  have hb : v2 < P.n + 2 := by omega
  have hc2 : c2 < 2147483648 := by
    have : ((v2 : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
    omega
  obtain ⟨F, hF1⟩ := bucket_load ha.mem hb
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hR.r15, hR.rbx, idx_addrK 4 v2 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hR.r15, hR.rbx, idx_addrK 4 v2 (by omega), ← cellAddr, hdx,
    rb_low32 c2 (by omega) (by omega)]
  have hm := bucket_store ha.mem hb c2
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv' : v = BitVec.ofNat 64 (v2 + 1) := by
    simp (config := { zetaDelta := true }) only [v, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hR.rbx]; exact rb_succ v2
  clear_value v; subst hv'
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm, ha.fix⟩, ⟨rfl, hR.r15⟩⟩

end Track3.Targetcell
