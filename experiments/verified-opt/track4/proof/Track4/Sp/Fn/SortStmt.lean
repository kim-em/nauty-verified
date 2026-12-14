import Track4.Lib.SparseDispatch
import HexGraphIso.Nauty.Sparse.Cells

/-!
# Contracts of nausparse.c's `sortints` and `sortindirect` (statements)

Both are leaves generated from sorttemplates.c (`SORT_OF_SORT` 1 and 3) and called only from
`refine_sg`: `sortints(HITCELL, hitcells)` (twice) and `sortindirect(lab + v3, HITS, j - v3)`
(twice). Each pushes six registers, reserves `0x220` bytes and uses `0x78` bytes of the red zone
below that, so it asks for `sortD = 720` bytes of stack.

The array is described whole, as in the Clight specifications
(`NautyVerified/Proofs/Sparse/Sort/Satisfies.lean`, `.../Ints/Satisfies.lean`): `x` points at
entry `start` of the `int` array `X` at `p`, and the call sorts `X[start, start + len)`.

* `sortints`: afterwards the array holds some `Z` that agrees with `X` outside the segment and
  whose segment is HexGraphIso's `sortCells` of `X`'s segment (the numeric sort; this needs no
  distinctness). This is the post `refine_sg`'s Clight proof uses (`wp_sortHitcell`).
* `sortindirect`: afterwards the array is exactly HexGraphIso's `Sort.indirect X Y start len`
  (the order of equal keys is the template's, which `Sparse.refine` fixes); the keys `Y` at `q`
  are unchanged. This is the post `wp_sort` of `refine_sg`'s Clight proof uses.

Pointer hypotheses: `4 ≤ p` because the template's inclusive right cursor can step to
`x - 1` (compared unsigned), and no-wrap bounds below `2^47`.
-/

namespace Track4.Sp.Fn.SortStmt

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.SparseDispatch

/-- `sortints` (`chunk045`) and `sortindirect` (`chunk044`) in the sparse image. -/
abbrev sortintsA : Int := 0x408000
abbrev sortindirectA : Int := 0x4078f0
/-- Track 3's `t3s_sortints` (`chunk072`, sparse iteration 2), the target of `refine_sg`'s two
`sortints` calls; it falls back to `sortints` at `sortintsA`. -/
abbrev t3sSortintsA : Int := 0x40d9c0

/-- **`sortints(x, n)`** with `x = p + 4 start`, `n = len`: the segment `[start, start + len)` of
the `int` array `X` at `p` becomes `sortCells` of itself; the rest of `X` and `R` are unchanged. -/
def SortintsC (entry : Int64) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ R) ra t ∧
      t.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * start) ∧
      t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 len ∧
      start + len ≤ X.size ∧ len < 2 ^ 31 ∧
      (∀ i, start ≤ i → i < start + len → X[i]! < 2 ^ 31) ∧
      4 ≤ p.toNat ∧ p.toNat + 4 * X.size ≤ 2 ^ 47)
    (fun os t os' s => os' = os ∧ ∃ Z : Array Nat, Z.size = X.size ∧
      Z.extract start (start + len) =
        Hex.GraphIso.Nauty.Sparse.sortCells (X.extract start (start + len)) ∧
      (∀ q, q < start ∨ start + len ≤ q → Z[q]! = X[q]!) ∧
      SysV.Ret sortD (CellsAt 4 p (arrInt Z) X.size ⋆ R) ra t s)

/-- **`sortindirect(x, y, n)`** with `x = p + 4 start`, `y = q`, `n = len`: the `int` array `X` at
`p` becomes HexGraphIso's `Sort.indirect X Y start len`, where `Y` is the `int` array at `q`
(unchanged). Entries of the segment index `Y`; keys are `int`-range naturals. -/
def SortindirectC (entry : Int64) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (q : BitVec 64) (Y : Array Nat) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆
        (CellsAt 4 q (arrInt Y) Y.size ⋆ R)) ra t ∧
      t.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * start) ∧
      t.regs.rsi.toBitVec = q ∧
      t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 len ∧
      start + len ≤ X.size ∧ len < 2 ^ 31 ∧
      (∀ i, start ≤ i → i < start + len → X[i]! < Y.size) ∧
      Y.size ≤ 2 ^ 31 ∧ (∀ v < Y.size, Y[v]! < 2 ^ 31) ∧
      4 ≤ p.toNat ∧ p.toNat + 4 * X.size ≤ 2 ^ 47 ∧ q.toNat + 4 * Y.size ≤ 2 ^ 47)
    (fun os t os' s => os' = os ∧
      SysV.Ret sortD (CellsAt 4 p (arrInt (Hex.GraphIso.Nauty.Sparse.Sort.indirect X Y start len))
        X.size ⋆ (CellsAt 4 q (arrInt Y) Y.size ⋆ R)) ra t s)

-- The proofs: `Track4.Sp.Fn.Sortints` and `Track4.Sp.Fn.Sortindirect`.

end Track4.Sp.Fn.SortStmt
