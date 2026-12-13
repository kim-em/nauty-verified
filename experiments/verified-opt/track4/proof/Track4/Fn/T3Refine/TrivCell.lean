import Track4.Fn.T3Refine.TrivPart
import Track4.Fn.T3Refine.TrivScan
import Track4.Fn.T3Refine.TrivSplit
import Track4.Fn.T3Refine.TrivLink

/-!
# The trivial pass: region T's setup, the `.Lt_cell` loop (model `trivCells`), `SegTriv`
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- Region T's setup: `gptr = GRAPHROW(g, lab[split1], M)`, `prev = cell1 = 0`. -/
theorem tt_setup (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (split1 : Nat) (hF : Fx P) (ha : At t P s fr d) (hl : Loc s fr)
    (hT : MapT P d) (hs : split1 < P.n) (hlab : 0 ≤ s.lab split1 ∧ s.lab split1 < P.n)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hK : THide (∀ d' : MachineData, TB t P (s.lab split1).toNat s fr d' →
      d'.regs.r8.toBitVec = BitVec.ofNat 64 0 → d'.regs.r11.toBitVec = BitVec.ofNat 64 0 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA kT⟩ := by
  obtain ⟨Fl, hm⟩ := lab_load ha.mem hs
  have hn := hF.nlt
  have ea : P.pl + BitVec.ofInt 64 ((BitVec.ofNat 64 split1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pl split1 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  have hv : (s.lab split1).toNat < 2 ^ 31 := by omega
  have hv' : s.lab split1 = ((s.lab split1).toNat : Int) := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp
    rw [hT.r12, hrdx, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .stride) ?_
    tsimp; exact slot_eq ha.rsp .stride rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .g) ?_
    tsimp; exact slot_eq ha.rsp .g rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  refine hK.out _ ⟨⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, hl, hT.congr rfl rfl rfl rfl rfl, ?_⟩
    ?_ ?_
  · tsimp
    rw [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.g, BitVec.ofInt_toInt, ofInt_ofBytes_toBytes 64 8 rfl,
      ha.fix.stride, BitVec.ofInt_natCast, sx_nat hv' hv, gRow, ← BitVec.ofNat_mul]
    congr 2
    ac_rfl
  · tsimp; rw [BitVec.xor_self]; rfl
  · tsimp; rw [BitVec.xor_self]; rfl

end Track3.Refine
