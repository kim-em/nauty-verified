/-!
# The model of `t3_isautom`

Track 3's `t3_isautom` (`track3/asm/t3.s`, at `0x40a380` in the iteration-8 ELF `bac6ab7b`) is
naugraph.c's `isautom` for undirected graphs (`digraph = 0`): for every vertex `i < n` and every
member `q > i` of row `i`, it tests `perm[q] ∈ row perm[i]`, returning `0` at the first failure
and `1` at the end. Within a word the members are taken from the *lowest* set bit (the largest
element first; `b = popcnt(x ^ -x)`, then `x &= x - 1`); the C, and the iteration-3 asm, take the
least element first. `Order.lean` proves that the two orders give the same answer
(`run_order_indep`) and that every read is in bounds whatever the order (`reads_in_bounds`).

This model mirrors the assembly loop by loop, on decoded memory contents: the graph words as
`Nat → BitVec 64` (row `v` is the words `g (m * v) .. g (m * v + m - 1)`; nauty's bit order,
element `64 k + j` is the bit `63 - j` of word `k`), `perm` as `Nat → Int` (`int` cells).
It is the meeting point of the Kraken proof of the assembly and the pure proof that it computes
HexGraphIso's `Hex.GraphIso.Nauty.isautom` (`Pure*.lean`).

Loops (labels of `t3.s`; one register map per head, see the asm header and
`track3/lead/handoffs/IA-isautom.md`):
* `bits`  `.Lia_bits` (`x ≠ 0`) and `.Lia_word` (`x = 0`): the model's `x = 0` test is the
  asm's `test %rax, %rax` at each of the three places that set `x`;
* `rows`  `.Lia_row` (the row loop; `.Lia_next` is its latch).

In the bit step, `b = lo x = popcnt(x ^ -x)` (for `x ≠ 0`, `63 - ctz x`: nauty's index of the
lowest set bit), the new pending word is `x &&& (x - 1)` (that bit cleared), the vertex is
`64 * w + b` and the membership test is `pgp[pj / 64] &&& bit pj` (the asm shifts the word left by
`pj & 63` and tests the sign: the same bit, `and_bit_ne`/`Bit.lean`). Both loops are fuelled and
return `none` on running out of fuel; the pure proof shows that the fuel `run` gives suffices.
-/

namespace Track3.Isautom

/-- The inputs: `n`, `m`, the graph words, and `perm` (an `int` array). -/
structure Par where
  n : Nat
  m : Nat
  g : Nat → BitVec 64
  perm : Nat → Int

/-- nauty's `bit[c & 63]` = `0x8000000000000000 >> (c & 63)`. -/
def bit (c : Nat) : BitVec 64 := (1#64 <<< 63) >>> (c % 64)

/-- `0x7fffffffffffffff >> SETBT(i)`: the bits of `i`'s word after position `i`. -/
def after (i : Nat) : BitVec 64 := 0x7fffffffffffffff#64 >>> (i % 64)

/-- `popcnt(x ^ -x)`: for `x ≠ 0`, nauty's (MSB-first) index of the lowest set bit of `x`,
i.e. the largest pending element of the word (`PureBits.lo_eq`: `63 - ctz x`). -/
def lo (x : BitVec 64) : Nat := (x ^^^ -x).cpop.toNat

/-- The membership test `ISELEMENT(pgp, pj)`, `pgp = g + m * perm[i]`, `pj = perm[q]`. -/
def maps (P : Par) (i q : Nat) : Bool :=
  P.g (P.m * (P.perm i).toNat + (P.perm q).toNat / 64) &&& bit (P.perm q).toNat != 0

/-- The bit loop `.Lia_bits` of row `i`, at word `w` with the pending bits `x`:
`some false` = `return FALSE`, `some true` = the row is done (`++w == m`). -/
def bits (P : Par) (i w : Nat) (x : BitVec 64) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    if x = 0#64 then
      if w + 1 = P.m then some true
      else bits P i (w + 1) (P.g (P.m * i + (w + 1))) fuel
    else
      let b := lo x
      if maps P i (64 * w + b) then bits P i w (x &&& (x - 1#64)) fuel
      else some false

/-- The first pending word of row `i`: `pg[SETWD(i)] & (0x7fff... >> SETBT(i))`. -/
def first (P : Par) (i : Nat) : BitVec 64 := P.g (P.m * i + i / 64) &&& after i

/-- The row loop `.Lia_row`, from row `i`. -/
def rows (P : Par) (i : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    if P.n ≤ i then some true
    else
      match bits P i (i / 64) (first P i) (65 * P.m) with
      | none => none
      | some false => some false
      | some true => rows P (i + 1) fuel

/-- The whole routine: the returned `eax` is `1` iff `run P = some true`. -/
def run (P : Par) : Option Bool := rows P 0 (P.n + 1)

end Track3.Isautom
