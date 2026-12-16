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
import NautyVerified.Statement.Expected

/-! Declarations of `Track4.Fn.Harness.MainDefs` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Harness.MainDefs` imports this module. -/

namespace Track4.Fn.Harness.MainDefs

open Track4

open NautyVerified.Statement Hex.GraphIso

/-- The colours `main` reads, vertex by vertex (Clight `Harness.colours`). -/
def colours {n k : Nat} (G : Colored n k) : List Nat :=
  (List.finRange n).map fun v => (G.coloring.cells.get v).val

/-- Vertex `v`'s colour (Clight `Harness.keyOf`). -/
def keyOf {n k : Nat} (G : Colored n k) (v : Nat) : Nat := (colours G)[v]!

/-- The largest colour, from 0 (`main`'s `cmp`/`cmovl` loop at `0x4010d0`). -/
def maxc {n k : Nat} (G : Colored n k) : Nat := (colours G).foldl max 0

/-- The vertices of colour `c`, in increasing order. -/
def clsOf (key : Nat → Nat) (n c : Nat) : List Nat := (List.range n).filter fun v => key v = c

/-- What the `lab` loop has listed after colours below `c` and vertices of colour `c` below
`j` (Clight `Harness.listed`). -/
def listed (key : Nat → Nat) (n c j : Nat) : List Nat :=
  (List.range c).flatMap (clsOf key n) ++ (List.range j).filter fun v => key v = c

/-- `lab` after listing `listed key n c j` into a zeroed array. -/
def labAfter (key : Nat → Nat) (n c j : Nat) : Nat → Int := fun x =>
  if x < (listed key n c j).length then ((listed key n c j)[x]! : Int) else 0

/-- `ptn` after listing `listed key n c j` into a zeroed array (1 at each listed position). -/
def ptnAfter (key : Nat → Nat) (n c j : Nat) : Nat → Int := fun x =>
  if x < (listed key n c j).length then 1 else 0

/-- `ptn` after the end-marking loop (`0x401220`) has processed positions below `i`, with `lab`
holding `L`: 0 where a cell ends (the last position, or the next vertex has another colour). -/
def endPtn (key : Nat → Nat) (L : List Nat) (n i : Nat) : Nat → Int := fun x =>
  if x < i ∧ (x + 1 = n ∨ key L[x]! ≠ key L[x + 1]!) then 0 else 1

/-- What `movslq` of a 4-byte cell holding `v` loads. -/
def i32 (v : Int) : Int := (BitVec.ofInt 32 v).toInt

/-- What `mov` of an 8-byte cell holding `v` loads. -/
def i64 (v : Int) : Int := (BitVec.ofInt 64 v).toInt

end Track4.Fn.Harness.MainDefs
