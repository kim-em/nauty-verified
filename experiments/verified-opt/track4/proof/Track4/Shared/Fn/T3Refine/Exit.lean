import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Proofs.Refine.CellList
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.NtcPlace
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Setwords

/-! Declarations of `Track4.Fn.T3Refine.Exit` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.T3Refine.Exit` imports this module. -/

namespace Track3.Refine

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap




open NautyVerified.Spec (SetRep)

open Hex.GraphIso.Nauty (VSet RefineSt)

theorem sep_cast {X Y : Mem 64 → Prop} {m : Mem 64} (e : X = Y) (h : X m) : Y m := e ▸ h

end Track3.Refine
