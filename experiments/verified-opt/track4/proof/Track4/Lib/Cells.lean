import Kraken.X64.OmniSemantics
import Kraken.SeparationMem

/-!
# Arrays in memory

`CellsAt k a vs n`: the `n` cells of `k` bytes from `a`, cell `i` holding the integer `vs i`
(little-endian, two's complement). This is the representation of every C array in the track-4
proofs: `int` arrays (`k = 4`), `setword` arrays (`k = 8`), `char` buffers (`k = 1`), pointers
(`k = 8`).

`CellsAt.focus` splits out cell `i` with a frame that does not depend on the cell's value, so the
same frame serves for a load from the cell and for a store to it (`CellsAt.update`).
-/

namespace Track4

open Std.ExtHashMap

/-- `vs` with value `v` at `i`. -/
def upd (vs : Nat → Int) (i : Nat) (v : Int) : Nat → Int := fun j => if j = i then v else vs j

@[simp] theorem upd_self (vs : Nat → Int) (i : Nat) : upd vs i (vs i) = vs := by
  funext j; by_cases h : j = i <;> simp [upd, h]

/-- The bytes of one cell. -/
def cell (k : Nat) (a : BitVec 64) (v : Int) : Mem 64 → Prop := Eq ((Int.toBytes k v).At a)

/-- The address of cell `i`. -/
def cellAddr (k : Nat) (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 (k * i)

/-- `n` cells of `k` bytes from `a`, holding `vs 0, …, vs (n-1)`. -/
def CellsAt (k : Nat) (a : BitVec 64) (vs : Nat → Int) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => CellsAt k a vs n ⋆ cell k (cellAddr k a n) (vs n)

/-- The cells only depend on the first `n` values. -/
theorem CellsAt.congr {k : Nat} {a : BitVec 64} {vs ws : Nat → Int} :
    ∀ {n : Nat}, (∀ i < n, vs i = ws i) → CellsAt k a vs n = CellsAt k a ws n
  | 0, _ => rfl
  | n + 1, h => by
    rw [CellsAt, CellsAt, CellsAt.congr (fun i hi => h i (by omega)), h n (by omega)]

/-- Cell `i` and a frame that does not depend on its value. -/
theorem CellsAt.focus (k : Nat) (a : BitVec 64) (vs : Nat → Int) :
    ∀ (n i : Nat), i < n → ∃ F, ∀ v,
      CellsAt k a (upd vs i v) n = cell k (cellAddr k a i) v ⋆ F
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    by_cases hi : i = n
    · subst hi
      refine ⟨CellsAt k a vs i, fun v => ?_⟩
      rw [CellsAt, CellsAt.congr (ws := vs) (fun j hj => by simp [upd, Nat.ne_of_lt hj]),
        sep_comm]
      simp [upd]
    · obtain ⟨F, hF⟩ := CellsAt.focus k a vs n i (by omega)
      refine ⟨F ⋆ cell k (cellAddr k a n) (vs n), fun v => ?_⟩
      rw [CellsAt, hF, sep_assoc]
      simp [upd, Ne.symm hi]

/-- Cell `i` of the array, with a frame. -/
theorem CellsAt.extract {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n i : Nat} (hi : i < n) :
    ∃ F, CellsAt k a vs n = cell k (cellAddr k a i) (vs i) ⋆ F := by
  obtain ⟨F, hF⟩ := CellsAt.focus k a vs n i hi
  exact ⟨F, by simpa using hF (vs i)⟩

/-- Storing `v` into cell `i`: with the frame of `focus`, the array becomes the updated one. -/
theorem CellsAt.update {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n i : Nat} {F : Mem 64 → Prop}
    (hF : ∀ v, CellsAt k a (upd vs i v) n = cell k (cellAddr k a i) v ⋆ F) (v : Int) :
    (cell k (cellAddr k a i) v ⋆ F) = CellsAt k a (upd vs i v) n :=
  (hF v).symm

end Track4
