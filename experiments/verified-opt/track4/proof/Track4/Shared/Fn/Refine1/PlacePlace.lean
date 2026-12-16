import HexGraphIso.Nauty.Invariant.OrbitComplete
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.CountWin
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.NtcPlace
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Setwords

/-! Declarations of `Track4.Fn.Refine1.PlacePlace` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Refine1.PlacePlace` imports this module. -/

open Kraken (Layout WellFormedLayout)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap

open NautyVerified.Spec (SetRep bitAt)

open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.Fn.Refine1

variable {n : Nat}

theorem ckpt' {exe : Kraken.Executable Instr ConstExpr} {P : MachineState → Prop} {d : MachineData}
    {pc : Int64} (h : ∀ s', s' = d → Eventually (step1 exe) P ⟨s', pc⟩) :
    Eventually (step1 exe) P ⟨d, pc⟩ := h d rfl

def Hd (p : Prop) : Prop := p

theorem ofN64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [decide_eq_decide]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro h; rw [h]

end Track4.Fn.Refine1.Place
