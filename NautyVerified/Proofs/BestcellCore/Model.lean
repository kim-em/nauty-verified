import NautyVerified.Proofs.RefineCells.Model

/-!
# The model of `bestcell_core`

`bestcell_core` (`c/opt/naugraph.c`) is the body of `bestcell`, taking its arguments and the
arrays `workperm`, `workset` and `bucket` through `struct nv_bc`. On track 2 it is replaced
by `asm/bestcell_core.S` (`experiments/hybrid`). This file is the meeting point of three
proofs: the C function against the model (Clight), the assembly against the model (Kraken),
and the model against HexGraphIso's `bestcell` (pure).

The model mirrors the C loop by loop on decoded contents (`int` arrays as `Nat → Int`,
`set` arrays as `Nat → BitVec 64`, indexed by element): the scan for the starts of the
nonsingleton cells into `workperm[0..nnt)` (`starts`), `bucket[0..nnt)` cleared from the top
(`zeroDown`), the first labels cached in `workperm[nnt..2nnt)` (`cache`), the loop over
`v2 = 1 .. nnt-1` (`rows`) with the pair path for a two-element cell (`pairs`, the shift and
xor test) and the window path otherwise (`EMPTYSET`, `addCell`, the window scans `firstNz`
and `lastNz`, and `pairsW` with the word loop `orDown`), and the first argmax (`argmax`).
Bits are `NV_BIT`'s (`RefineCells.bit`). It returns `none` outside its domain (`Dom`) and when
a scan of `ptn` or of `workset` does not end within its fuel, where the C function's
behaviour is not claimed. `lab`, `ptn` and the graph are only read.
-/

namespace NautyVerified.BestcellCore

open NautyVerified.RefineCells (upd bit addElt)

/-- The inputs `bestcell_core` only reads. `g k` is the `k`th word of the graph. -/
structure Par where
  n : Nat
  m : Nat
  level : Int
  g : Nat → BitVec 64
  lab : Nat → Int
  ptn : Nat → Int

/-- The contents `bestcell_core` writes (and reads back). -/
structure St where
  workperm : Nat → Int
  workset : Nat → BitVec 64
  bucket : Nat → Int

/-- The domain of the model, on the read-only inputs. `last` ends every scan of `ptn`
within `[0, n)`; `lab` makes every label a row index and a bit of a row. -/
structure Dom (P : Par) : Prop where
  n_pos : 0 < P.n
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  last : P.ptn (P.n - 1) ≤ P.level
  lab : ∀ i < P.n, 0 ≤ P.lab i ∧ P.lab i < P.n

instance (P : Par) : Decidable (Dom P) :=
  if h : 0 < P.n ∧ P.n ≤ 64 * P.m ∧ 64 * P.m < 2 ^ 31 ∧ P.ptn (P.n - 1) ≤ P.level ∧
      (∀ i < P.n, 0 ≤ P.lab i ∧ P.lab i < P.n) then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_le, d.m_lt, d.last, d.lab⟩

/-- The row `GRAPHROW(g, v, m)` of the vertex `v`, word by word. -/
def row (P : Par) (v : Nat) : Nat → BitVec 64 := fun k => P.g (v * P.m + k)

/-- `while (ptn[i] > level) ++i;` from `i`, with at most `k` steps: the first `j ≥ i` with
`ptn[j] ≤ level`, `none` if not within `k` steps. -/
def skip (P : Par) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i => if P.ptn i > P.level then skip P k (i + 1) else some i

/-- The first loop, `while (i < n) { if (ptn[i] > level) { workperm[nnt++] = i;
while (ptn[i] > level) ++i; } ++i; }`, from `i` with `nnt` starts found so far, with at
most `k` rounds (each inner scan with fuel `n`). Returns `nnt` and the state. -/
def starts (P : Par) : Nat → Nat → Nat → St → Option (Nat × St)
  | 0, i, nnt, s => if i < P.n then none else some (nnt, s)
  | k + 1, i, nnt, s =>
    if i < P.n then
      if P.ptn i > P.level then
        match skip P P.n i with
        | some j => starts P k (j + 1) (nnt + 1) { s with workperm := upd s.workperm nnt i }
        | none => none
      else starts P k (i + 1) nnt s
    else some (nnt, s)

/-- `for (i = k; --i >= 0;) bucket[i] = 0;` -/
def zeroDown : Nat → St → St
  | 0, s => s
  | k + 1, s => zeroDown k { s with bucket := upd s.bucket k 0 }

/-- `for (i = j; i < j + k; ++i) workperm[nnt+i] = lab[workperm[i]];`, from `i = j` with
`k` indices left. -/
def cache (P : Par) (nnt : Nat) : Nat → Nat → St → St
  | 0, _, s => s
  | k + 1, i, s =>
    cache P nnt k (i + 1)
      { s with workperm := upd s.workperm (nnt + i) (P.lab (s.workperm i).toNat) }

/-- `++bucket[v1]; ++bucket[v2];` -/
def bump (v1 v2 : Nat) (s : St) : St :=
  let s := { s with bucket := upd s.bucket v1 (s.bucket v1 + 1) }
  { s with bucket := upd s.bucket v2 (s.bucket v2 + 1) }

/-- The pair test `((gp[SETWD(a)] >> (63 - SETBT(a))) ^ (gp[SETWD(b)] >> (63 - SETBT(b)))) & 1`
for the row `gr` and the members `a`, `b` of a two-element cell. -/
def pairTest (gr : Nat → BitVec 64) (a b : Nat) : Bool :=
  ((gr (a / 64) >>> (63 - a % 64)) ^^^ (gr (b / 64) >>> (63 - b % 64))) &&& 1#64 != 0#64

/-- The pair path's inner loop `for (v1 = j; v1 < j + k; ++v1)` for the cell `{a, b}` of
`v2`: the row of `workperm[nnt+v1]` and the pair test. -/
def pairs (P : Par) (nnt v2 a b : Nat) : Nat → Nat → St → St
  | 0, _, s => s
  | k + 1, v1, s =>
    let gr := row P (s.workperm (nnt + v1)).toNat
    pairs P nnt v2 a b k (v1 + 1) (if pairTest gr a b then bump v1 v2 s else s)

/-- `EMPTYSET(workset, m)`: `for (i = j; i < j + k; ++i) workset[i] = 0;` from `i = j`. -/
def clear : Nat → Nat → St → St
  | 0, _, s => s
  | k + 1, i, s => clear k (i + 1) { s with workset := upd s.workset i 0#64 }

/-- `do { ++i; ADDELEMENT(workset, lab[i]); } while (ptn[i] > level);` from `i` (the cell's
start), with at most `k` steps. -/
def addCell (P : Par) : Nat → Nat → St → Option St
  | 0, _, _ => none
  | k + 1, i, s =>
    let s := { s with workset := addElt s.workset (P.lab i).toNat }
    if P.ptn i > P.level then addCell P k (i + 1) s else some s

/-- `for (wlo = i; workset[wlo] == 0; ++wlo) {}`, with at most `k` steps. -/
def firstNz (ws : Nat → BitVec 64) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i => if ws i = 0#64 then firstNz ws k (i + 1) else some i

/-- `for (wn = j; workset[wn-1] == 0; --wn) {}`, with at most `k` steps (`none` at `wn = 0`). -/
def lastNz (ws : Nat → BitVec 64) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, j => if j = 0 then none else if ws (j - 1) = 0#64 then lastNz ws k (j - 1) else some j

/-- The word loop `for (i = lo + k; --i >= lo;) { setword1 |= workset[i] & gp[i];
setword2 |= workset[i] & ~gp[i]; }` with `k` words left, on `(setword1, setword2)`. -/
def orDown (ws gr : Nat → BitVec 64) (lo : Nat) : Nat → BitVec 64 × BitVec 64 → BitVec 64 × BitVec 64
  | 0, acc => acc
  | k + 1, (s1, s2) =>
    orDown ws gr lo k (s1 ||| (ws (lo + k) &&& gr (lo + k)), s2 ||| (ws (lo + k) &&& ~~~gr (lo + k)))

/-- The window path's inner loop `for (v1 = j; v1 < j + k; ++v1)` for `v2` over the window
`[wlo, wn)` of `workset`: the word loop and the test `setword1 != 0 && setword2 != 0`. -/
def pairsW (P : Par) (nnt v2 wlo wn : Nat) : Nat → Nat → St → St
  | 0, _, s => s
  | k + 1, v1, s =>
    let gr := row P (s.workperm (nnt + v1)).toNat
    let r := orDown s.workset gr wlo (wn - wlo) (0#64, 0#64)
    pairsW P nnt v2 wlo wn k (v1 + 1) (if r.1 != 0#64 && r.2 != 0#64 then bump v1 v2 s else s)

/-- One `v2` round: the pair path if `ptn[i+1] <= level` for the start `i = workperm[v2]`,
the window path otherwise. -/
def round (P : Par) (nnt v2 : Nat) (s : St) : Option St :=
  let i := (s.workperm v2).toNat
  if P.ptn (i + 1) ≤ P.level then
    some (pairs P nnt v2 (P.lab i).toNat (P.lab (i + 1)).toNat v2 0 s)
  else
    match addCell P P.n i (clear P.m 0 s) with
    | none => none
    | some s =>
      match firstNz s.workset P.m 0, lastNz s.workset P.m P.m with
      | some wlo, some wn => some (pairsW P nnt v2 wlo wn v2 0 s)
      | _, _ => none

/-- `for (v2 = j; v2 < j + k; ++v2)`. -/
def rows (P : Par) (nnt : Nat) : Nat → Nat → St → Option St
  | 0, _, s => some s
  | k + 1, v2, s =>
    match round P nnt v2 s with
    | some s => rows P nnt k (v2 + 1) s
    | none => none

/-- `for (i = j; i < j + k; ++i) if (bucket[i] > v2) { v1 = i; v2 = bucket[i]; }` -/
def argmax (bucket : Nat → Int) : Nat → Nat → Nat → Int → Nat
  | 0, _, v1, _ => v1
  | k + 1, i, v1, v2 =>
    if bucket i > v2 then argmax bucket k (i + 1) i (bucket i) else argmax bucket k (i + 1) v1 v2

/-- `bestcell_core` on its domain: the result (`n` if no cell is nonsingleton, else the
start `workperm[v1]` of the first cell of greatest count) and the final contents. -/
def run (P : Par) (s : St) : Option (Int × St) :=
  if Dom P then
    match starts P (P.n + 1) 0 0 s with
    | none => none
    | some (nnt, s) =>
      if nnt = 0 then some (P.n, s) else
      match rows P nnt (nnt - 1) 1 (cache P nnt nnt 0 (zeroDown nnt s)) with
      | none => none
      | some s => some (s.workperm (argmax s.bucket (nnt - 1) 1 0 (s.bucket 0)), s)
  else none

/-! ## Bytes

The routine's regions, as byte lists (each byte a `Nat` below 256), in the order the
external semantics lists them: the graph (`8mn` bytes, read), `lab`, `ptn` (`4n`, read),
`workperm` (`4n`), `workset` (`8m`) and `bucket` (`4n`). The other inputs are the `int`
fields `level`, `m`, `n`. The byte helpers are `RefineCells`'. -/

open NautyVerified.RefineCells (intAt wordAt ints words)

/-- The model's inputs from the scalar fields and the region bytes. -/
def decode (level m n : Int) : List (List Nat) → Option (Par × St)
  | [g, lab, ptn, wp, ws, bucket] =>
    if 0 ≤ m ∧ 0 ≤ n then
      some ({ n := n.toNat, m := m.toNat, level, g := wordAt g, lab := intAt lab,
              ptn := intAt ptn },
            { workperm := intAt wp, workset := wordAt ws, bucket := intAt bucket })
    else none
  | _ => none

/-- The new contents of every region (the read-only ones unchanged). -/
def encode (P : Par) (s : St) (ins : List (List Nat)) : List (List Nat) :=
  [ins.getD 0 [], ins.getD 1 [], ins.getD 2 [], ints s.workperm P.n, words s.workset P.m,
   ints s.bucket P.n]

/-- `bestcell_core` on bytes: the result and the new region contents. -/
def onBytes (level m n : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode level m n ins with
  | some (P, s) => (run P s).map fun (r, s') => (r, encode P s' ins)
  | none => none

/-- `workperm[0..n)` and `bucket[0..n)` zeroed: what `bestcell_core` does first (check39 BZ,
moved from `bestcell`). -/
def zeroWB (n : Nat) (s : St) : St :=
  { s with workperm := fun i => if i < n then 0 else s.workperm i,
           bucket := fun i => if i < n then 0 else s.bucket i }

/-- `bestcell_core` on bytes, zeroing `workperm[0..n)` and `bucket[0..n)` first: the result and
the new region contents. -/
def onBytesZ (level m n : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode level m n ins with
  | some (P, s) => (run P (zeroWB P.n s)).map fun (r, s') => (r, encode P s' ins)
  | none => none

end NautyVerified.BestcellCore
