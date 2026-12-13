import NautyVerified.Proofs.Sparse.RefineSg.Model

/-!
# The model of `bestcell_sg_core`

`bestcell_sg_core` (`experiments/hybrid/bench/bcsg_split.py` on `c/opt/nausparse.c`) is the
body of nausparse.c's `bestcell_sg` after its four `DYNALLOC1`s, with `bestcell_sg_count`,
taking its arguments and the work arrays through `struct nv_bcsg`. On track 2 it is
replaced by `asm/bestcell_sg_core.S` (`experiments/hybrid`). This file is the meeting point
of three proofs: the C function against the model (Clight), the assembly against the model
(Kraken), and the model against HexGraphIso's `Sparse.bestcell` (pure, `Hex.lean`).

The model mirrors the C loop by loop on decoded contents (`int` arrays as `Nat → Int`, the
`size_t` array `v` as `Nat → Nat`, indexed by element), with `START = w1`,
`SIZE = w1 + n/2`, `NNTCELL = w2`, `HITS = w3`, `stack = w3 + n/2`, `COUNT = w4`:

* the scan (`scan`, with the cell's fill loop `fill`): `START[nnt]`, `SIZE[nnt]` and
  `NNTCELL[lab[j]] = nnt` for each nonsingleton cell, `NNTCELL[lab[i]] = n` for each
  singleton;
* `HITS[i] = COUNT[i] = 0` for `i < nnt` (`zero`);
* the cell loop (`cellLoop`): stop once `maxcnt >= nnt`, skip a cell whose first vertex's
  degree is at most `maxcnt`, else count (`count`: the hit pass `hitPass`, listing each
  cell on its first hit on the stack, then the stack pass `stackPass`, counting the cells
  hit fewer times than their size and clearing their hits), keeping the first greatest;
* the result `START[j]`, or `n` when there is no nonsingleton cell.

The C's `++hts[k]` is an `int` increment, which the model wraps (`i32`) as C's (CompCert's)
and the machine's semantics do; the counts never reach `2^31` (each is at most a degree).
The model does not follow the assembly's run-length counting of consecutive hits of one
cell (the Kraken proof bridges that).

It returns `none` outside its domain (`Dom`, on the read-only inputs, decidable) and when
the scan does not end within its fuel (it does on `Dom`), where the C function's behaviour
is not claimed. `v`, `d`, `e`, `lab` and `ptn` are only read.

## What `Dom` gives

`last` ends every cell within `[0, n)`; `lab` makes every label an index of `NNTCELL`, and
`onto` (with `lab`, a permutation) makes the scan write `NNTCELL` at every vertex, so every
value read from it is `n` or a cell index below `nnt`; `deg` keeps each row within `e`, and
`e` makes every neighbour read an index of `NNTCELL`. From these: `nnt ≤ n/2` (each
nonsingleton cell has two positions), so `START`, `SIZE`, `HITS` and the stack (at most
`nnt` entries) stay within their halves; the counts are below `2^31`.

## Test coverage

`experiments/hybrid/bench/bcsg_model_test.sh` (see its header) builds the sparse program with
gcc from `c/opt/nausparse.c` split by `bcsg_split.py`, with the C `bestcell_sg_core` called
through a tracer (`bcsg_trace.py`, `bcsg_trace.inc`) that dumps the fields and all nine
regions before and after a call, and checks each dumped call with a compiled Lean checker
(`BcsgModelCheck.lean`): `Dom` holds on the decoded entry state, the run succeeds, and the
result and the bytes of `w1 .. w4` equal the C's (`lab`, `ptn` unchanged). Calls with
`n ≤ 200` and `elen ≤ 4096` also go through `onBytes` itself, compared with the
phase-by-phase tabulated run every call goes through.

At freezing: the 149 opt-bench sparse inputs (137 call `bestcell_sg`, 12 never do): 18234
records (of 82468 calls; the first 200 of each search, every 97th, the first 25 taking each
path, and 3 synthetic all-singleton calls per input), all equal, `n` up to 3072, `elen` up
to 1624350; and the 52 `tests/fixtures` graphs: 233 records, all equal (all through
`onBytes`). Paths (records, corpus + fixtures): no nonsingleton cell 393 + 58, one cell
181 + 100, the `maxcnt >= nnt` stop 7718 + 3, a skip on the degree 8074 + 44, `di = 0`
0 + 92, a singleton neighbour 16587 + 53, a push 17036 + 87, a repeated hit 10708 + 45, no
hits 946 + 103, a join counted 17036 + 86, a full cell 1577 + 5, a later best 12834 + 51, a
tie 10733 + 26, the `nv_bcsg_e0` convention (no edges) 0 + 43.
-/

namespace NautyVerified.Sparse.BestcellSgCore

open NautyVerified.Sparse.RefineSg (upd i32 uAt sAt arr)

/-- The inputs `bestcell_sg_core` only reads: the scalar fields and the arrays `v`, `d`, `e`,
`lab`, `ptn`. -/
structure Par where
  n : Nat
  level : Int
  elen : Nat
  v : Nat → Nat
  d : Nat → Int
  e : Nat → Int
  lab : Nat → Int
  ptn : Nat → Int

/-- The contents `bestcell_sg_core` writes (and reads back): `w1` (`START`, `SIZE`), `w2`
(`NNTCELL`), `w3` (`HITS`, the stack), `w4` (`COUNT`). -/
structure St where
  w1 : Nat → Int
  w2 : Nat → Int
  w3 : Nat → Int
  w4 : Nat → Int

/-- The domain of the model, on the read-only inputs. -/
structure Dom (P : Par) : Prop where
  n_pos : 0 < P.n
  n_lt : P.n < 2 ^ 31
  last : P.ptn (P.n - 1) ≤ P.level
  lab : ∀ i < P.n, 0 ≤ P.lab i ∧ P.lab i < P.n
  onto : ∀ p < P.n, ∃ i < P.n, P.lab i = (p : Int)
  deg : ∀ k < P.n, 0 ≤ P.d k ∧ P.v k + (P.d k).toNat ≤ P.elen
  e : ∀ k < P.n, ∀ j < (P.d k).toNat, 0 ≤ P.e (P.v k + j) ∧ P.e (P.v k + j) < P.n

instance (P : Par) : Decidable (Dom P) :=
  if h : 0 < P.n ∧ P.n < 2 ^ 31 ∧ P.ptn (P.n - 1) ≤ P.level ∧
      (∀ i < P.n, 0 ≤ P.lab i ∧ P.lab i < P.n) ∧ (∀ p < P.n, ∃ i < P.n, P.lab i = (p : Int)) ∧
      (∀ k < P.n, 0 ≤ P.d k ∧ P.v k + (P.d k).toNat ≤ P.elen) ∧
      (∀ k < P.n, ∀ j < (P.d k).toNat, 0 ≤ P.e (P.v k + j) ∧ P.e (P.v k + j) < P.n) then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_lt, d.last, d.lab, d.onto, d.deg, d.e⟩

/-! ## The scan -/

/-- `do NNTCELL[lab[j]] = nnt; while (ptn[j++] > level);` from `j`, with at most `k` steps:
the new `j` (one past the cell's end) and the state, `none` if not within `k` steps. -/
def fill (P : Par) (nnt : Nat) : Nat → Nat → St → Option (Nat × St)
  | 0, _, _ => none
  | k + 1, j, s =>
    let s := { s with w2 := upd s.w2 (P.lab j).toNat nnt }
    if P.ptn j > P.level then fill P nnt k (j + 1) s else some (j + 1, s)

/-- `while (i < n) { if (ptn[i] > level) { START[nnt] = i; j = i; do NNTCELL[lab[j]] = nnt;
while (ptn[j++] > level); SIZE[nnt] = j-i; ++nnt; i = j; } else { NNTCELL[lab[i]] = n; ++i; } }`
from `i` with `nnt` cells found so far, with at most `k` rounds (each fill with fuel `n`).
Returns `nnt` and the state. -/
def scan (P : Par) : Nat → Nat → Nat → St → Option (Nat × St)
  | 0, i, nnt, s => if i < P.n then none else some (nnt, s)
  | k + 1, i, nnt, s =>
    if i < P.n then
      if P.ptn i > P.level then
        match fill P nnt P.n i { s with w1 := upd s.w1 nnt i } with
        | some (j, s) =>
          scan P k j (nnt + 1) { s with w1 := upd s.w1 (P.n / 2 + nnt) ((j - i : Nat) : Int) }
        | none => none
      else scan P k (i + 1) nnt { s with w2 := upd s.w2 (P.lab i).toNat P.n }
    else some (nnt, s)

/-- `for (i = j; i < j + k; ++i) HITS[i] = COUNT[i] = 0;`, from `i = j`. -/
def zero : Nat → Nat → St → St
  | 0, _, s => s
  | k + 1, i, s => zero k (i + 1) { s with w3 := upd s.w3 i 0, w4 := upd s.w4 i 0 }

/-! ## `bestcell_sg_count` -/

/-- The hit pass `do { k = nn[*ep]; ++ep; if (k != n) { if (hts[k] == 0)
stack[hitcells++] = k; ++hts[k]; } } while (--di > 0);` over `k` neighbours from `e[p]`, on
`(w3, hitcells)` (`hts = w3`, `stack = w3 + n/2`, `nn = w2`). -/
def hitPass (P : Par) (w2 : Nat → Int) : Nat → Nat → (Nat → Int) × Nat → (Nat → Int) × Nat
  | 0, _, st => st
  | k + 1, p, (w3, hc) =>
    let c := w2 (P.e p).toNat
    if c ≠ (P.n : Int) then
      let (w3, hc) := if w3 c.toNat = 0 then (upd w3 (P.n / 2 + hc) c, hc + 1) else (w3, hc)
      hitPass P w2 k (p + 1) (upd w3 c.toNat (i32 (w3 c.toNat + 1)), hc)
    else hitPass P w2 k (p + 1) (w3, hc)

/-- The stack pass `do { k = stack[h]; if (hts[k] < sz[k]) ++cnt; hts[k] = 0; }
while (++h < hitcells);` over `k` entries from `h`, on `(w3, cnt)` (`sz = w1 + n/2`). -/
def stackPass (P : Par) (w1 : Nat → Int) : Nat → Nat → (Nat → Int) × Nat → (Nat → Int) × Nat
  | 0, _, st => st
  | k + 1, h, (w3, cnt) =>
    let c := (w3 (P.n / 2 + h)).toNat
    let cnt := if w3 c < w1 (P.n / 2 + c) then cnt + 1 else cnt
    stackPass P w1 k (h + 1) (upd w3 c 0, cnt)

/-- `bestcell_sg_count(e, vi, di, n, NNTCELL, HITS, stack, SIZE)` with `di` neighbours
(the do-while loops run iff their counts are positive): the state and the count. -/
def count (P : Par) (s : St) (vi di : Nat) : St × Nat :=
  let (w3, hc) := hitPass P s.w2 di vi (s.w3, 0)
  let (w3, cnt) := stackPass P s.w1 hc 0 (w3, 0)
  ({ s with w3 := w3 }, cnt)

/-! ## The cell loop -/

/-- The body of the cell loop after its `break` test, for cell `i`: `k = lab[START[i]];
di = d[k]; if (di > maxcnt) { vi = v[k]; k = bestcell_sg_count(...); if (k > maxcnt) { j = i;
maxcnt = k; } }` on `(j, maxcnt)` and the state. -/
def cellStep (P : Par) (i : Nat) (jm : Nat × Int) (s : St) : (Nat × Int) × St :=
  let k := (P.lab (s.w1 i).toNat).toNat
  if P.d k > jm.2 then
    let (s, cnt) := count P s (P.v k) (P.d k).toNat
    if (cnt : Int) > jm.2 then ((i, cnt), s) else (jm, s)
  else (jm, s)

/-- `for (i = q; i < q + r; ++i) { if (maxcnt >= nnt) break; ... }` on `(j, maxcnt)` and the
state. -/
def cellLoop (P : Par) (nnt : Nat) : Nat → Nat → Nat × Int → St → (Nat × Int) × St
  | 0, _, jm, s => (jm, s)
  | r + 1, i, jm, s =>
    if jm.2 ≥ (nnt : Int) then (jm, s) else
    let (jm, s) := cellStep P i jm s
    cellLoop P nnt r (i + 1) jm s

/-- `bestcell_sg_core` on its domain: the result (`n` if no cell is nonsingleton, else
`START[j]` for the first cell `j` of greatest count) and the final contents. -/
def run (P : Par) (s : St) : Option (Int × St) :=
  if Dom P then
    match scan P (P.n + 1) 0 0 s with
    | none => none
    | some (nnt, s) =>
      if nnt = 0 then some (P.n, s) else
      let ((j, _), s) := cellLoop P nnt nnt 0 (0, -1) (zero nnt 0 s)
      some (s.w1 j, s)
  else none

/-! ## Bytes

The routine's regions, as byte lists (each byte a `Nat` below 256), in the order the
external semantics lists them: `v` (`8n`, read), `d` (`4n`, read), `e` (`4 elen`, read),
`lab`, `ptn` (`4n`, read), `w1`, `w2`, `w3`, `w4` (`4n`). The other inputs are the fields
`elen` (`size_t`), `level` and `n` (`int`). The byte helpers are `RefineSg`'s. -/

/-- The model's inputs from the scalar fields and the region bytes. -/
def decode (elen level n : Int) : List (List Nat) → Option (Par × St)
  | [v, d, e, lab, ptn, w1, w2, w3, w4] =>
    if 0 ≤ elen ∧ 0 ≤ n then
      some ({ n := n.toNat, level, elen := elen.toNat, v := uAt 8 v, d := sAt 4 d, e := sAt 4 e,
              lab := sAt 4 lab, ptn := sAt 4 ptn },
            { w1 := sAt 4 w1, w2 := sAt 4 w2, w3 := sAt 4 w3, w4 := sAt 4 w4 })
    else none
  | _ => none

/-- The new contents of every region (the read-only ones unchanged). -/
def encode (P : Par) (s : St) (ins : List (List Nat)) : List (List Nat) :=
  [ins.getD 0 [], ins.getD 1 [], ins.getD 2 [], ins.getD 3 [], ins.getD 4 [],
   arr 4 s.w1 P.n, arr 4 s.w2 P.n, arr 4 s.w3 P.n, arr 4 s.w4 P.n]

/-- `bestcell_sg_core` on bytes: the result and the new region contents. -/
def onBytes (elen level n : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode elen level n ins with
  | some (P, s) => (run P s).map fun (r, s') => (r, encode P s' ins)
  | none => none

end NautyVerified.Sparse.BestcellSgCore
