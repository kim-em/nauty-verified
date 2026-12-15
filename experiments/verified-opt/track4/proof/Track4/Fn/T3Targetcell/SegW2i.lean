import Track4.Fn.T3Targetcell.TcRSegs
import Track4.Fn.T3Targetcell.SegWLib

/-!
# `SegW2i`: `.Ltc_W2init` (`t3_tcR`'s re-entry for several words) to `.Ltc_W2`

The two moves that ended the it10 `SegW1` (`w1_body`'s exit branch).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track3.Refine (at_eq ofInt_ofBytes_toBytes)

variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
/-- **`SegW2i`** proved. -/
theorem segW2i_ok : SegW2i := by
  intro t P s fr d st v2 e lo hi ha hm
  have h1 := fr_load ha.mem .ws
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .ws rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ha.kcCongr rfl rfl rfl ha.mem,
    ⟨hm.c.kcCongr rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, ?_, ?_⟩⟩
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv]; exact hm.rdi
  · exact hm.rdi
  · exact hm.r8
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.ws, ptrI, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Track3.Targetcell
