import Track4.Proc
import NautyVerified.Statement.Expected
import NautyVerified.Statement.SparseExpected

/-!
# Track 4's end-to-end statements

`ImageCorrect img encodes expected stackNeed`: for every graph `G` in the valid domain and every
input `ins` encoding it, the process Linux starts from the image `img` with `ins` on standard
input (in the text format `decimalLines`) and a stack of at least `stackNeed n` bytes always
exits with status 0, having written exactly `expected G` to standard output and nothing to any
other file. "Always" means every execution, under every choice the operating-system model leaves
open (partial reads and writes, `mmap` addresses) and every initial value of the registers and
the stack that `EntryState` leaves open.

The track-4 theorems instantiate it with the images `load` builds from the exact ELF bytes, and
an explicit `stackNeed`.
-/

namespace Track4

open NautyVerified.Statement Hex.GraphIso

/-- The end-to-end property of an image, for inputs `encodes` and outputs `expected`. -/
def ImageCorrect {Graph : Nat → Nat → Type} (img : Image)
    (encodes : ∀ {n k : Nat}, Graph n k → List Int → Prop)
    (expected : ∀ {n k : Nat}, Graph n k → List Int) (stackNeed : Nat → Nat) : Prop :=
  ∀ {n k : Nat} (G : Graph n k), 0 < n → n ≤ maxN → k ≤ maxN →
    ∀ ins, encodes G ins →
    ∀ stackBytes σ, stackNeed n ≤ stackBytes →
      EntryState img (decimalLines ins) stackBytes σ →
      Eventually (Proc.step img)
        (fun σ' => σ'.exit = some 0 ∧ WroteExactly σ'.os (decimalLines (expected G))) σ

/-- Dense nauty's end-to-end property. -/
abbrev DenseCorrect (img : Image) (stackNeed : Nat → Nat) : Prop :=
  ImageCorrect (Graph := fun n k => Colored n k) img Encodes expected stackNeed

/-- Sparse nauty's end-to-end property. -/
abbrev SparseCorrect (img : Image) (stackNeed : Nat → Nat) : Prop :=
  ImageCorrect (Graph := fun n k => Sparse.Colored n k) img SparseEncodes expectedSparse stackNeed

end Track4
