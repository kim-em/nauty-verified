import NautyVerified.Proofs.RefineCells.Model

/-!
# The model of `nv_put_core`

`long nv_put_core(int *a, long n, long j, long pos, unsigned char *buf)` (`c/opt/nv_io.c`,
`c_source.nv_io_put_core`) writes the decimal text of a run of small numbers
`a[j], a[j+1], ...` into `buf`; `nv_put_ints` calls it with `buf = nv_pis` and copies the text
into `nv_outbuf`. On track 2 it is replaced by `experiments/hybrid/asm/nv_put_core.S`, whose
header is the informal specification. This file is the meeting point of the proofs: the C
function against the model (Clight), the assembly against the model (Kraken), and the model
against `nv_put`'s output (`IO.lineD`, in `PutCore/Text.lean`).

The model mirrors the C loop: `text x` is the digits of `x` (`0 ≤ x ≤ 9999`) without leading
zeros, then `'\n'`; `word x` is the 8 bytes stored for `x` (its text, then zeros). From
`k = 0`, `len = 0`, each round reads `x = a[j+k]`, stops if `x` is not in `[0, 9999]`,
otherwise stores `word x` at `buf + len`, adds `|text x|` to `len` and one to `k`, and stops
if `pos + len > NV_CAP - 24` or `j + k = n`. The domain (`Dom`) has `a[j]` in range, so at
least one number is converted. It returns `(k << 32) | len` and the new contents of `buf`
(`a` is only read). It returns `none` outside its domain.
-/

namespace NautyVerified.PutCore

open NautyVerified.RefineCells (intAt)

/-- `NV_CAP`, the length of `buf` (`nv_pis`) and of the shim's buffers. -/
def cap : Nat := 32768

/-- `NV_CAP - 24`: the largest `pos + len` after which the C continues. -/
def limit : Nat := cap - 24

/-- The decimal text of `x` (for `x ≤ 9999`): its digits without leading zeros, as ASCII,
then `'\n'` (10). -/
def text (x : Nat) : List Nat :=
  if x < 10 then [48 + x, 10]
  else if x < 100 then [48 + x / 10, 48 + x % 10, 10]
  else if x < 1000 then [48 + x / 100, 48 + x / 10 % 10, 48 + x % 10, 10]
  else [48 + x / 1000, 48 + x / 100 % 10, 48 + x / 10 % 10, 48 + x % 10, 10]

/-- The 8 bytes stored for `x`: `text x`, then zero bytes. -/
def word (x : Nat) : List Nat := text x ++ List.replicate (8 - (text x).length) 0

/-- `b` with `c` stored at offset `o` (`b` keeps its length when `o + |c| ≤ |b|`). -/
def put (b : List Nat) (o : Nat) (c : List Nat) : List Nat :=
  b.take o ++ c ++ b.drop (o + c.length)

/-- A number the routine converts: `(unsigned long)(long)x <= 9999`. -/
def Small (x : Int) : Prop := 0 ≤ x ∧ x ≤ 9999

instance (x : Int) : Decidable (Small x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The inputs `nv_put_core` reads: `n`, `j`, `pos`, the `int`s `a i` of `a[0..n)`, and the
entry contents of `buf` (`NV_CAP` bytes). -/
structure Par where
  n : Nat
  j : Nat
  pos : Nat
  a : Nat → Int
  buf : List Nat

/-- The domain of the model: `0 ≤ j < n < 2^31`, `a[j]` in `[0, 9999]`,
`pos ≤ NV_CAP - 24`, and `buf` of `NV_CAP` bytes. -/
structure Dom (P : Par) : Prop where
  j_lt : P.j < P.n
  n_lt : P.n < 2 ^ 31
  first : Small (P.a P.j)
  pos_le : P.pos ≤ limit
  buf_len : P.buf.length = cap

instance (P : Par) : Decidable (Dom P) :=
  if h : P.j < P.n ∧ P.n < 2 ^ 31 ∧ Small (P.a P.j) ∧ P.pos ≤ limit ∧ P.buf.length = cap then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.j_lt, d.n_lt, d.first, d.pos_le, d.buf_len⟩

/-- The loop state: `k` numbers converted, `len` bytes of text, `buf`'s contents. -/
structure St where
  k : Nat
  len : Nat
  buf : List Nat

/-- `for (;;) { w = a[j + k]; if (w > 9999) break; ... store word w at buf + len;
len += |text w|; k++; if (pos + len > NV_CAP - 24) break; if (j + k >= n) break; }`,
at most `f` rounds. -/
def loop (P : Par) : Nat → St → St
  | 0, s => s
  | f + 1, s =>
    let x := P.a (P.j + s.k)
    if ¬ Small x then s else
    let s' : St := ⟨s.k + 1, s.len + (text x.toNat).length, put s.buf s.len (word x.toNat)⟩
    if limit < P.pos + s'.len ∨ P.n ≤ P.j + s'.k then s' else loop P f s'

/-- `nv_put_core` on its domain: the loop from `k = 0`, `len = 0` (it never runs out of
fuel: each round but the last has `j + k < n`). -/
def run (P : Par) : Option St :=
  if Dom P then some (loop P (P.n - P.j) ⟨0, 0, P.buf⟩) else none

/-- The returned value, `(k << 32) | len`. -/
def result (s : St) : Nat := s.k * 2 ^ 32 + s.len

/-! ## Bytes

The routine's regions, as byte lists (each byte a `Nat` below 256), in the order the
external semantics lists them: `a` (`4n` bytes, read) and `buf` (`NV_CAP` bytes, written;
its entry bytes are kept past the last store). The other inputs are the `long` arguments
`n`, `j`, `pos`. -/

/-- The model's inputs from the scalar arguments and the region bytes. -/
def decode (n j pos : Int) : List (List Nat) → Option Par
  | [a, buf] =>
    if 0 ≤ n ∧ 0 ≤ j ∧ 0 ≤ pos then
      some { n := n.toNat, j := j.toNat, pos := pos.toNat, a := intAt a, buf := buf }
    else none
  | _ => none

/-- The contents of every region after the call: `a` unchanged, `buf` the loop's. -/
def encode (ins : List (List Nat)) (s : St) : List (List Nat) := [ins.getD 0 [], s.buf]

/-- `nv_put_core` on bytes: the result and the region contents. -/
def onBytes (n j pos : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode n j pos ins with
  | some P => (run P).map fun s => ((result s : Nat), encode ins s)
  | none => none

end NautyVerified.PutCore
