import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Proofs.Refine.CellList
import NautyVerified.Spec.Bestcell
import NautyVerified.Spec.CountWin
import NautyVerified.Spec.InvPerm
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.NtcPlace
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Testcanlab
import NautyVerified.Spec.Updatecan
import NautyVerified.Spec.VSet
import NautyVerified.Spec.WordCmp

/-! Declarations of `Track4.Lib.NautyTop` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Lib.NautyTop` imports this module. -/

namespace Track4.NautyTop

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Hex.GraphIso.Nauty (VSet Search)


/-- The harness's `ptn` for cell ends `ends` (verbatim copy of Clight `Harness.harnessPtn`):
`0` at a cell end, `1` elsewhere. -/
def harnessPtn (n : Nat) (ends : List Nat) : Array Nat :=
  Array.ofFn (n := n) fun i => if i.val ∈ ends then 0 else 1

end Track4.NautyTop
