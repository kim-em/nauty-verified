import NautyVerified.Proofs.IsautomCore.Model

/-!
# The model of `permset_core`

`permset_core(set1, set2, m, n, perm)` (`c/opt/naugraph.c`) is nautil's `permset` with `n` as
an extra argument (the length of `perm`) and no global table: `testcanlab` and `updatecan`
call it in place of `permset`. On track 2 it is replaced by `asm/permset_core.S`
(`experiments/hybrid`). This file is the meeting point of three proofs: the C function
against the model (Clight), the assembly against the model (Kraken), and the model against
HexGraphIso's `permset` (pure).

The model mirrors the C loop by loop on decoded contents (`set1` as `Nat → BitVec 64` indexed
by word, `perm` as `Nat → Int`): `set2` starts empty (`EMPTYSET`), then the words
`w = 0 .. m-1` of `set1` (`words`), and within a word the loop `while (setw)` (`bits`) that
takes the first element `b` by the C's six-step search (`Isautom.clzOf`), clears it with
`setw &= BITMASK(b)` and adds `perm[TIMESWORDSIZE(w) + b]` to `set2` (`NV_ADD`). It reads
`set1` and `perm`, writes `set2` (its entry contents are not read), and returns `0`. It
returns `none` outside its domain (`Dom`), and when `bits` runs out of fuel (it never does:
each step clears a later bit).
-/

namespace NautyVerified.PermsetCore

open NautyVerified.RefineCells (addElt)
open NautyVerified.Proofs.Isautom (clzOf)
open NautyVerified.IsautomCore (bitmask)

/-- The inputs `permset_core` reads. `set1 k` is the `k`th word of `set1`. -/
structure Par where
  n : Nat
  m : Nat
  set1 : Nat → BitVec 64
  perm : Nat → Int

/-- The domain of the model. `perm` maps `[0, n)` into itself; `tail`: `set1` has no element
at a position in `[n, 64 m)` (so every element found indexes `perm` below `n`, and every
image is an element of `set2`'s `m` words). -/
structure Dom (P : Par) : Prop where
  n_pos : 0 < P.n
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  perm : ∀ i < P.n, 0 ≤ P.perm i ∧ P.perm i < P.n
  tail : ∀ j < 64 * P.m - P.n, (P.set1 ((P.n + j) / 64)).getMsbD ((P.n + j) % 64) = false

instance (P : Par) : Decidable (Dom P) :=
  if h : 0 < P.n ∧ P.n ≤ 64 * P.m ∧ 64 * P.m < 2 ^ 31 ∧
      (∀ i < P.n, 0 ≤ P.perm i ∧ P.perm i < P.n) ∧
      (∀ j < 64 * P.m - P.n, (P.set1 ((P.n + j) / 64)).getMsbD ((P.n + j) % 64) = false) then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_le, d.m_lt, d.perm, d.tail⟩

/-- `while (setw != 0) { b = FIRSTBIT(setw); setw &= BITMASK(b);
pos = perm[TIMESWORDSIZE(w) + b]; NV_ADD(set2, pos); }` on the word `x` of word index `w`,
from the contents `s` of `set2`, at most `k` rounds. -/
def bits (P : Par) (w : Nat) : Nat → BitVec 64 → (Nat → BitVec 64) → Option (Nat → BitVec 64)
  | 0, x, s => if x = 0#64 then some s else none
  | k + 1, x, s =>
    if x = 0#64 then some s else
    let b := clzOf x
    bits P w k (x &&& bitmask b) (addElt s (P.perm (64 * w + b)).toNat)

/-- `for (; w < m; ++w) { setw = set1[w]; while ... }` from word `w`, `k` words left. -/
def words (P : Par) : Nat → Nat → (Nat → BitVec 64) → Option (Nat → BitVec 64)
  | 0, _, s => some s
  | k + 1, w, s =>
    match bits P w 64 (P.set1 w) s with
    | some s' => words P k (w + 1) s'
    | none => none

/-- `permset_core` on its domain: the contents of `set2` after
`for (w = 0; w < m; ++w) set2[w] = 0;` and the word loop. -/
def run (P : Par) : Option (Nat → BitVec 64) :=
  if Dom P then words P P.m 0 fun _ => 0#64 else none

/-! ## Bytes

The routine's regions, as byte lists (each byte a `Nat` below 256), in the order the
external semantics lists them: `set1` (`8m` bytes, read), `set2` (`8m`, written; its entry
bytes are not used) and `perm` (`4n`, read). The other inputs are the `int` arguments `m`,
`n`. The byte helpers are `RefineCells`'. -/

open NautyVerified.RefineCells (intAt wordAt)

/-- The model's inputs from the scalar arguments and the region bytes. -/
def decode (m n : Int) : List (List Nat) → Option Par
  | [set1, _, perm] =>
    if 0 ≤ m ∧ 0 ≤ n then
      some { n := n.toNat, m := m.toNat, set1 := wordAt set1, perm := intAt perm }
    else none
  | _ => none

/-- The contents of every region after the call: `set1` and `perm` unchanged, `set2` the
`m` words of `s`. -/
def encode (P : Par) (ins : List (List Nat)) (s : Nat → BitVec 64) : List (List Nat) :=
  [ins.getD 0 [], RefineCells.words s P.m, ins.getD 2 []]

/-- `permset_core` on bytes: the result (`0`) and the region contents. -/
def onBytes (m n : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode m n ins with
  | some P => (run P).map fun s => (0, encode P ins s)
  | none => none

end NautyVerified.PermsetCore
