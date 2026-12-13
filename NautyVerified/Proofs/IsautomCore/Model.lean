import NautyVerified.Proofs.RefineCells.Model
import NautyVerified.Proofs.Isautom.Clz

/-!
# The model of `isautom_core`

`isautom_core(g, perm, digraph, m, n)` (`c/opt/naugraph.c`) is the body of `isautom`, which
stays as the wrapper `return (boolean)isautom_core(g,perm,digraph,m,n);`. On track 2 it is
replaced by `asm/isautom_core.S` (`experiments/hybrid`). This file is the meeting point of
three proofs: the C function against the model (Clight), the assembly against the model
(Kraken), and the model against HexGraphIso's `isautom` (pure).

The model mirrors the C loop by loop on decoded contents (the graph as `Nat → BitVec 64`
indexed by word, `perm` as `Nat → Int`): the rows `i = 0 .. n-1` (`rows`), each from the word
`w = SETWD(i)` masked by `BITMASK(SETBT(i))`, or from word `0` unmasked if `digraph`
(`rowStart`), the words `w .. m-1` (`words`), and within a word the loop `while (setwd)`
(`bits`) that takes the first element `b` by the C's six-step search (`Isautom.clzOf`),
clears it with `setwd &= BITMASK(b)`, and returns `FALSE` as soon as
`!ISELEMENT(pgp, perm[TIMESWORDSIZE(w) + b])`. It reads only `g` and `perm`, writes nothing,
and returns `1` (`TRUE`) or `0` (`FALSE`). It returns `none` outside its domain (`Dom`), and
when `bits` runs out of fuel (it never does: each step clears a later bit).
-/

namespace NautyVerified.IsautomCore

open NautyVerified.RefineCells (isElt)
open NautyVerified.Proofs.Isautom (clzOf)

/-- The inputs `isautom_core` reads. `g k` is the `k`th word of the graph. -/
structure Par where
  n : Nat
  m : Nat
  digraph : Int
  g : Nat → BitVec 64
  perm : Nat → Int

/-- The row `GRAPHROW(g, v, m)` of the vertex `v`, word by word. -/
def row (P : Par) (v : Nat) : Nat → BitVec 64 := fun k => P.g (v * P.m + k)

/-- The domain of the model. `perm` maps rows to rows; `tail`: no row has an element at a
position in `[n, 64 m)` (so every element found indexes `perm` below `n`). -/
structure Dom (P : Par) : Prop where
  n_pos : 0 < P.n
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  perm : ∀ i < P.n, 0 ≤ P.perm i ∧ P.perm i < P.n
  tail : ∀ v < P.n, ∀ j < 64 * P.m - P.n,
    (row P v ((P.n + j) / 64)).getMsbD ((P.n + j) % 64) = false

instance (P : Par) : Decidable (Dom P) :=
  if h : 0 < P.n ∧ P.n ≤ 64 * P.m ∧ 64 * P.m < 2 ^ 31 ∧
      (∀ i < P.n, 0 ≤ P.perm i ∧ P.perm i < P.n) ∧
      (∀ v < P.n, ∀ j < 64 * P.m - P.n,
        (row P v ((P.n + j) / 64)).getMsbD ((P.n + j) % 64) = false) then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_le, d.m_lt, d.perm, d.tail⟩

/-- `BITMASK(b) = 0x7FFFFFFFFFFFFFFF >> b`: the positions after `b`. -/
@[inline] def bitmask (b : Nat) : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64 >>> b

/-- `while (setwd) { b = FIRSTBIT(setwd); setwd &= BITMASK(b);
posp = perm[TIMESWORDSIZE(w) + b]; if (!ISELEMENT(pgp, posp)) return FALSE; }` on the word
`x` of word index `w`, with the row `gp = GRAPHROW(g, pgp, m)`, at most `k` rounds: `some true`
when `setwd` becomes `0`, `some false` at the early exit. -/
def bits (P : Par) (gp : Nat → BitVec 64) (w : Nat) : Nat → BitVec 64 → Option Bool
  | 0, x => if x = 0#64 then some true else none
  | k + 1, x =>
    if x = 0#64 then some true else
    let b := clzOf x
    if isElt gp (P.perm (64 * w + b)).toNat then bits P gp w k (x &&& bitmask b)
    else some false

/-- `for (;;) { while (setwd) ...; if (++w == M) break; setwd = pg[w]; }` for the row `i`
(`pg`) from the word `w` with first word `x`, `k` words left after `w`. -/
def words (P : Par) (i : Nat) (gp : Nat → BitVec 64) : Nat → Nat → BitVec 64 → Option Bool
  | k, w, x =>
    match bits P gp w 64 x with
    | some true =>
      match k with
      | 0 => some true
      | k + 1 => words P i gp k (w + 1) (row P i (w + 1))
    | r => r

/-- `pos = (digraph ? -1 : i)`, and the start word index and word: `w = 0, setwd = pg[0]`
for `pos < 0`, else `w = SETWD(pos), setwd = pg[w] & BITMASK(SETBT(pos))`. -/
def rowStart (P : Par) (i : Nat) : Nat × BitVec 64 :=
  if P.digraph ≠ 0 then (0, row P i 0) else (i / 64, row P i (i / 64) &&& bitmask (i % 64))

/-- `for (pg = g, i = j; i < j + k; pg += M, ++i)`, `pgp = GRAPHROW(g, perm[i], M)`. -/
def rows (P : Par) : Nat → Nat → Option Bool
  | 0, _ => some true
  | k + 1, i =>
    let st := rowStart P i
    match words P i (row P (P.perm i).toNat) (P.m - 1 - st.1) st.1 st.2 with
    | some true => rows P k (i + 1)
    | r => r

/-- `isautom_core` on its domain: `1` (`TRUE`) or `0` (`FALSE`). -/
def run (P : Par) : Option Int :=
  if Dom P then (rows P P.n 0).map fun r => if r then 1 else 0 else none

/-! ## Bytes

The routine's regions, as byte lists (each byte a `Nat` below 256), in the order the
external semantics lists them: the graph (`8mn` bytes) and `perm` (`4n`), both only read.
The other inputs are the `int` arguments `digraph`, `m`, `n`. The byte helpers are
`RefineCells`'. -/

open NautyVerified.RefineCells (intAt wordAt)

/-- The model's inputs from the scalar arguments and the region bytes. -/
def decode (digraph m n : Int) : List (List Nat) → Option Par
  | [g, perm] =>
    if 0 ≤ m ∧ 0 ≤ n then
      some { n := n.toNat, m := m.toNat, digraph, g := wordAt g, perm := intAt perm }
    else none
  | _ => none

/-- The contents of every region after the call: unchanged. -/
def encode (ins : List (List Nat)) : List (List Nat) := [ins.getD 0 [], ins.getD 1 []]

/-- `isautom_core` on bytes: the result and the (unchanged) region contents. -/
def onBytes (digraph m n : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode digraph m n ins with
  | some P => (run P).map fun r => (r, encode ins)
  | none => none

end NautyVerified.IsautomCore
