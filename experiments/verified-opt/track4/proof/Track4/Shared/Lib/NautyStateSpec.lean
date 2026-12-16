import HexGraphIso.Nauty.Invariant.OrbitComplete
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.Setwords
import Track4.Lib.Cells

/-! Declarations of `Track4.Lib.NautyStateSpec` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Lib.NautyStateSpec` imports this module. -/

namespace Track4.NautyState

open Std Std.ExtHashMap

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open NautyVerified.Spec (SetRep)

open Hex.GraphIso.Nauty (VSet Search)


/-- An `int` argument passed on the stack: the 8-byte slot at `a`, whose low 32 bits are `x`. -/
def ArgInt (a : BitVec 64) (x : Int) : Mem 64 → Prop := fun m =>
  ∃ v : BitVec 64, v.setWidth 32 = BitVec.ofInt 32 x ∧ cell 8 a v.toInt m

/-- How nauty.c's nodes return an `Exit` (Clight `exitValue`): the returned level and the
`needshortprune` flag. -/
def exitValue (level : Nat) : Hex.GraphIso.Nauty.Exit → Int × Bool
  | .done => (level, false)
  | .unwind target short => (target, short)
  | .fuel => (level, false)

/-- The node fuel HexGraphIso uses at `level`. -/
abbrev nodeFuel (n level : Nat) : Nat := n + 3 - level

/-- The active set `refine` takes (Clight `Dispatch.ActiveOk`). -/
def ActiveOk {n : Nat} (ptn : Array Nat) (level numcells : Nat) (active : VSet n) : Prop :=
  (∀ v, active.mem v = true → v = 0 ∨ ptn[v - 1]! ≤ level) ∧ active.card ≤ numcells

end Track4.NautyState
