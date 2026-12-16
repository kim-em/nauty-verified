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

/-! Declarations of `Track4.Fn.Refine1.PlaceBase` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Refine1.PlaceBase` imports this module. -/

open Kraken (Layout WellFormedLayout)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap

open NautyVerified.Spec (SetRep bitAt)

open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.Fn.Refine1

variable {n : Nat}

theorem u64_ofNat (x : UInt64) (k : Nat) : BitVec.ofNat k x.toNat = x.toBitVec.setWidth k := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

end Track4.Fn.Refine1.Place
