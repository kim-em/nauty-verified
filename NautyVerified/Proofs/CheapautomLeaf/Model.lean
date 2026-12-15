import NautyVerified.Proofs.RefineCells.Model

/-!
# The model of `cheapautom`

`cheapautom(ptn, level, digraph, n)` (dense `c/opt/naugraph.c`; the sparse
`cheapautom_sg` in `c/opt/nausparse.c` is the same function, `Source.cheapautom_sg_eq`) is
replaced on track 2 by `asm/cheapautom.S` (`experiments/hybrid`), under both names. This
file is the meeting point of three proofs: the C function against the model (through
HexGraphIso's `cheapautom`, `CheapautomLeaf.Hex`), the assembly against the model (Kraken),
and the model against HexGraphIso's `cheapautom` (pure).

The model is the index-by-index form of the C loop with its early exit: `scan` walks
`i = 0 .. n-1` with `ex` (vertices seen in closed nontrivial cells minus those cells),
`nnt` (closed nontrivial cells) and `cur` (the vertices of the current cell before `i`).
`ptn[i] > level` continues the current cell; otherwise `i` ends a cell, and a nontrivial one
(`cur > 0`) updates `ex += cur`, `nnt += 1` and returns `FALSE` if `ex > nnt + 1 && ex > 4`.
These `ex` and `nnt` are the C's `i + 1 + k - n` and `nnt` at the cell's end. With no exit
the result is `TRUE` (the C's final test then holds: `Hex.scan_hex`). The result is `0` if
`digraph != 0`, `1` if `n <= 0`, and otherwise needs the last cell closed
(`ptn[n-1] <= level`, signed), which is the C's (and the assembly's) footprint condition:
the inner loop stops only at such an entry.
-/

namespace NautyVerified.CheapautomLeaf

/-- The inputs `cheapautom` reads: `n`, `level`, `digraph` and the `int`s of `ptn`. -/
structure Par where
  n : Nat
  level : Int
  digraph : Int
  ptn : Nat → Int

/-- The domain of the model: `int` ranges, and the last cell closed when the scan runs. -/
structure Dom (P : Par) : Prop where
  n_lt : P.n < 2 ^ 31
  level_ge : -2 ^ 31 ≤ P.level
  level_lt : P.level < 2 ^ 31
  ptn_ge : ∀ i < P.n, -2 ^ 31 ≤ P.ptn i
  ptn_lt : ∀ i < P.n, P.ptn i < 2 ^ 31
  last : P.digraph = 0 → 0 < P.n → P.ptn (P.n - 1) ≤ P.level

instance (P : Par) : Decidable (Dom P) :=
  if h : P.n < 2 ^ 31 ∧ -2 ^ 31 ≤ P.level ∧ P.level < 2 ^ 31 ∧ (∀ i < P.n, -2 ^ 31 ≤ P.ptn i) ∧
      (∀ i < P.n, P.ptn i < 2 ^ 31) ∧ (P.digraph = 0 → 0 < P.n → P.ptn (P.n - 1) ≤ P.level) then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_lt, d.level_ge, d.level_lt, d.ptn_ge, d.ptn_lt, d.last⟩

/-- The scan from index `i` with `k` indices left, `ex`, `nnt` and `cur` as above. -/
def scan (P : Par) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | k + 1, i, ex, nnt, cur =>
    if P.level < P.ptn i then scan P k (i + 1) ex nnt (cur + 1)
    else if cur = 0 then scan P k (i + 1) ex nnt 0
    else if nnt + 2 < ex + cur ∧ 4 < ex + cur then false
    else scan P k (i + 1) (ex + cur) (nnt + 1) 0

/-- The C's result: `0` if `digraph`, `1` if `n = 0`, else the scan's verdict. -/
def result (P : Par) : Int :=
  if P.digraph ≠ 0 then 0 else if P.n = 0 then 1 else if scan P P.n 0 0 0 0 then 1 else 0

/-- `cheapautom` on its domain. -/
def run (P : Par) : Option Int :=
  if Dom P then some (result P) else none

/-- The scan reads `ptn` only at the indices it walks. -/
theorem scan_congr {P Q : Par} (hl : P.level = Q.level) :
    ∀ k i ex nnt cur, (∀ j, i ≤ j → j < i + k → P.ptn j = Q.ptn j) →
      scan P k i ex nnt cur = scan Q k i ex nnt cur
  | 0, _, _, _, _, _ => rfl
  | k + 1, i, ex, nnt, cur, h => by
    have hi := h i (Nat.le_refl _) (by omega)
    have ih := fun ex nnt cur => scan_congr hl k (i + 1) ex nnt cur fun j h1 h2 => h j (by omega) (by omega)
    simp only [scan, hl, hi, ih]

/-- The result and the domain depend on `ptn` only below `n`. -/
theorem result_congr {P Q : Par} (hn : P.n = Q.n) (hl : P.level = Q.level) (hd : P.digraph = Q.digraph)
    (hp : ∀ i < P.n, P.ptn i = Q.ptn i) : result P = result Q := by
  unfold result
  rw [hn, hd, scan_congr hl Q.n 0 0 0 0 fun j _ h2 => hp j (by omega)]

theorem dom_congr {P Q : Par} (hn : P.n = Q.n) (hl : P.level = Q.level) (hd : P.digraph = Q.digraph)
    (hp : ∀ i < P.n, P.ptn i = Q.ptn i) : Dom P ↔ Dom Q := by
  constructor
  · intro d
    exact ⟨hn ▸ d.n_lt, hl ▸ d.level_ge, hl ▸ d.level_lt, fun i hi => hp i (hn ▸ hi) ▸ d.ptn_ge i (hn ▸ hi),
      fun i hi => hp i (hn ▸ hi) ▸ d.ptn_lt i (hn ▸ hi),
      fun h1 h2 => by
        have := d.last (hd ▸ h1) (hn ▸ h2)
        rw [hp _ (by omega), hn, hl] at this; exact this⟩
  · intro d
    exact ⟨hn ▸ d.n_lt, hl ▸ d.level_ge, hl ▸ d.level_lt, fun i hi => (hp i hi).symm ▸ d.ptn_ge i (hn ▸ hi),
      fun i hi => (hp i hi).symm ▸ d.ptn_lt i (hn ▸ hi),
      fun h1 h2 => by
        rw [hp _ (by omega), hn, hl]; exact d.last (hd ▸ h1) (hn ▸ h2)⟩

/-! ## Bytes

The routine's one region, `ptn` (`4n` bytes, read only), as a byte list (each byte a `Nat`
below 256). For `n <= 0` there is no region (the call reads nothing). The other inputs are the
`int` arguments `level`, `digraph`, `n`. The byte helpers are `RefineCells`'. -/

open NautyVerified.RefineCells (intAt)

/-- The model's inputs from the scalar arguments and the region bytes. -/
def decode (level digraph n : Int) : List (List Nat) → Option Par
  | [] => if n ≤ 0 then some { n := 0, level, digraph, ptn := fun _ => 0 } else none
  | [ptn] => if 0 < n then some { n := n.toNat, level, digraph, ptn := intAt ptn } else none
  | _ => none

/-- `cheapautom` on bytes: the result and the (unchanged) region contents. -/
def onBytes (level digraph n : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode level digraph n ins with
  | some P => (run P).map fun r => (r, ins)
  | none => none

end NautyVerified.CheapautomLeaf
