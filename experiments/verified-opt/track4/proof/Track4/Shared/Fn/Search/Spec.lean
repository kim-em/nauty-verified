import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.Bestcell
import NautyVerified.Spec.InvPerm
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Testcanlab
import NautyVerified.Spec.Updatecan
import NautyVerified.Spec.WordCmp

/-! Declarations of `Track4.Fn.Search.Spec` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Search.Spec` imports this module. -/

namespace Track4.Search

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Hex.GraphIso.Nauty (VSet Search)


/-- What the harness's `userautomproc` writes for the generator `g` on `n` points (verbatim
copy of Clight `Proofs/Search/Spec.lean`'s `genWords`, a CompCert-dependent module). -/
def genWords (g : Array Nat) (n : Nat) : List Int :=
  1 :: (List.range n).map fun i => ((g[i]! : Nat) : Int)

/-- The words written for a list of generators (verbatim copy of Clight `gensWords`). -/
def gensWords (gs : List (Array Nat)) (n : Nat) : List Int :=
  gs.flatMap fun g => genWords g n

end Track4.Search
