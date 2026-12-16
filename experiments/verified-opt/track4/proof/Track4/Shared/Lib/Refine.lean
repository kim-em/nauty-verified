import HexGraphIso.Nauty.Invariant.OrbitComplete
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Setwords
import Track4.Shared.Lib.Memset
import Track4.Shared.Lib.NautyState

/-! Declarations of `Track4.Lib.Refine` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Lib.Refine` imports this module. -/

namespace Track4.RefineC

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open NautyVerified.Spec (SetRep)

open Hex.GraphIso.Nauty (VSet RefineSt)

open Track4.NautyState

/-- `M` setwords at `p` representing `s`. -/
def SetAt {n : Nat} (p : BitVec 64) (M : Nat) (s : VSet n) : Mem 64 → Prop := fun m =>
  ∃ ws : Nat → BitVec 64, SetRep ws M s ∧ CellsAt 8 p (words ws) M m

/-- HexGraphIso's state at `refine`'s entry (Clight `initSt`). -/
def initSt {n : Nat} (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) : RefineSt n :=
  { lab, ptn, active, numcells, hint := 0, maxpos := 0, longcode := numcells }

/-- The stack arguments `active`, `code`, `m`, `n` above the return address `r`. -/
def StackArgs (r : BitVec 64) (pact pcode : BitVec 64) (M n : Nat) : Mem 64 → Prop :=
  cell 8 (r + 8) (ptr pact) ⋆ cell 8 (r + 16) (ptr pcode) ⋆ StackInt (r + 24) M ⋆
    StackInt (r + 32) n

/-- The facts about the arguments `refine` needs (Clight `PreOk` and `StOk` of `initSt`). -/
structure RefinePre (n M level : Nat) (lab ptn : Array Nat) (numcells : Nat) : Prop where
  n0 : 0 < n
  nlt : n < 1073741824
  nM : n ≤ 64 * M
  M0 : 0 < M
  Mlt : M < 33554432
  levlt : level < 2147483648
  labSize : lab.size = n
  labSmall : ∀ i < n, lab[i]! < n
  ptnSize : ptn.size = n
  ptnSmall : ∀ i < n, ptn[i]! < 2147483648
  ptnLast : ptn[n - 1]! ≤ level
  ncle : numcells ≤ n

end Track4.RefineC
