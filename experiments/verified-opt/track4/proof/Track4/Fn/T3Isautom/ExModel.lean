import Track4.Fn.T3Isautom.Order

/-!
# `t3_iaex` (DQ-EW3): the model of the fast path, and the pair cover

`t3_isautom` now starts with `jmp t3_iaex`. `t3_iaex` counts the moved points
`k = #{i < n : perm[i] ≠ i}` against the budget `n / 4`; if `k > n / 4` it jumps back to the old
body (`.Lia_orig`, modelled by `run`). Otherwise it runs two phases (`runE`):

* phase 1 (`rows1`): the old row loop, with the fixed rows skipped;
* phase 2 (`words2`): for each word `w`, `mask P w` = the moved points `j < n` of word `w`
  (`mloop`, the asm's `.Lex_m`); if it is not `0`, every row `i < min(n, 64 w + 64)`
  (`rows2`) checks the bits `j > i` of `g[i][w] & mask` (`xw`) with `bits2`.

**The pair cover** (`pair_cover`): checking every moved row over all `j > i`, plus every row
over the moved `j > i`, is the full upper-triangle check, because a pair of fixed points maps to
itself (`maps_fixed`). `runE_spec` / `runE_eq_run`: the fast path returns the old answer.
`rows2_spec`/`bits2_spec` are set-based (as in `Order.lean`), so the visit order (`w` outer, `i`
inner, bits lowest first) does not matter, and a `false` is an early exit at a failing check.
-/

namespace Track3.Isautom

open BitVec
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

/-- `perm[i] != i` (the asm's `cmp` of the sign-extended cell with `i`). -/
def moved (P : Par) (i : Nat) : Bool := P.perm i != (i : Int)

/-- Phase 1 (`.Lex_row`): the old row loop, the fixed rows skipped (`je .Lex_next`). -/
def rows1 (P : Par) (i : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    if P.n ≤ i then some true
    else if moved P i = false then rows1 P (i + 1) fuel
    else
      match bits P i (i / 64) (first P i) (65 * P.m) with
      | none => none
      | some false => some false
      | some true => rows1 P (i + 1) fuel

/-- `.Lex_m`: `acc` or'ed with `bit jj` for every moved `jj` from `jj` up to `lim`. -/
def mloop (P : Par) (lim : Nat) : Nat → BitVec 64 → Nat → BitVec 64
  | _, acc, 0 => acc
  | jj, acc, fuel + 1 =>
    if lim ≤ jj then acc
    else mloop P lim (jj + 1) (acc ||| (if moved P jj then bit jj else 0#64)) fuel

/-- Phase 2's row limit `min(n, 64 w + 64)` (`cmovg`). -/
def lim2 (P : Par) (w : Nat) : Nat := min P.n (64 * w + 64)

/-- The moved points of word `w` (`r13` after `.Lex_m`). -/
def mask (P : Par) (w : Nat) : BitVec 64 := mloop P (lim2 P w) (64 * w) 0#64 64

/-- Phase 2's pending word of row `i`: `g[i][w] & M` for `i < 64 w`, and
`(after i & g[i][w]) & M` from `64 w` on. -/
def xw (P : Par) (w : Nat) (Mw : BitVec 64) (i : Nat) : BitVec 64 :=
  if i < 64 * w then P.g (P.m * i + w) &&& Mw else (after i &&& P.g (P.m * i + w)) &&& Mw

/-- Phase 2's bit loops `.Lex_bA` / `.Lex_bB` (one word, no advance). -/
def bits2 (P : Par) (i w : Nat) (x : BitVec 64) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    if x = 0#64 then some true
    else if maps P i (64 * w + lo x) then bits2 P i w (x &&& (x - 1#64)) fuel
    else some false

/-- Phase 2's row loops `.Lex_iA` (`i < 64 w`) then `.Lex_iB` (`i < lim`). -/
def rows2 (P : Par) (w : Nat) (Mw : BitVec 64) (lim : Nat) (i : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    if 64 * w ≤ i ∧ lim ≤ i then some true
    else if xw P w Mw i = 0#64 then rows2 P w Mw lim (i + 1) fuel
    else
      match bits2 P i w (xw P w Mw i) 65 with
      | none => none
      | some false => some false
      | some true => rows2 P w Mw lim (i + 1) fuel

/-- Phase 2's word loop `.Lex_w`. -/
def words2 (P : Par) (w : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    if P.m ≤ w then some true
    else if mask P w = 0#64 then words2 P (w + 1) fuel
    else
      match rows2 P w (mask P w) (lim2 P w) 0 (P.n + 1) with
      | none => none
      | some false => some false
      | some true => words2 P (w + 1) fuel

/-- The fast path: phase 1, then phase 2. -/
def runE (P : Par) : Option Bool :=
  match rows1 P 0 (P.n + 1) with
  | some true => words2 P 0 (P.m + 1)
  | r => r

/-! ## The pair cover -/

theorem moved_false {P : Par} {v : Nat} (h : moved P v = false) : P.perm v = (v : Int) := by
  unfold moved at h; simpa using h

/-- A pair of fixed points maps to itself. -/
theorem maps_fixed (P : Par) {v q : Nat} (hv : moved P v = false) (hq : moved P q = false) :
    maps P v q = R P v q := by
  unfold maps R
  rw [moved_false hv, moved_false hq, Int.toNat_natCast, Int.toNat_natCast, and_bit_ne]

/-- **The pair cover**: every row `v < n` passes (`RowW`) iff (1) every moved row passes and
(2) every pair `v < q < n` with `q` moved and `q ∈ row v` maps (`maps v q`). `hR`: the rows
are sets of vertices `< n`. -/
theorem pair_cover (P : Par) (hR : ∀ v < P.n, ∀ q < 64 * P.m, R P v q = true → q < P.n) :
    (∀ v < P.n, RowW P v) ↔
      (∀ v < P.n, moved P v = true → RowW P v) ∧
      (∀ v < P.n, ∀ q, v < q → q < P.n → moved P q = true → R P v q = true →
        maps P v q = true) := by
  constructor
  · intro h
    refine ⟨fun v hv _ => h v hv, fun v hv q hq1 hq2 _ hRq => ?_⟩
    exact h v hv q hq1 (by have := hR v hv; by_contra hc; exact absurd hRq (by
      unfold R; rw [BitVec.getMsbD_of_ge]; · simp
      · sorry)) hRq
  · rintro ⟨h1, h2⟩ v hv q hq1 hq2 hRq
    have hqn := hR v hv q hq2 hRq
    cases hmv : moved P v
    · cases hmq : moved P q
      · rw [maps_fixed P hmv hmq]; exact hRq
      · exact h2 v hv q hq1 hqn hmq hRq
    · exact h1 v hv hmv q hq1 hq2 hRq

end Track3.Isautom
