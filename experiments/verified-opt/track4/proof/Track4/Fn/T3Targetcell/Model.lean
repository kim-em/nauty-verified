/-!
# The model of `t3_targetcell`

Track 3's `t3_targetcell` (`track3/asm/t3.s`) is naugraph.c's `targetcell` with `bestcell` in the
form of the lead's reference C (`track3/lead/iter2-design.md` §2): the starts of the nonsingleton
cells go to `workperm[0 .. nnt-1]`, their first vertices are cached in `workperm[nnt .. 2nnt-1]`,
and the joined-cell count of the pair `(v1, v2)` is two bit tests when cell `v2` has two
positions, else the test over the word window `[wlo, whi]` of cell `v2`'s vertex set.

This model mirrors the C loop by loop (one function per loop head, labels of the design), on
decoded memory contents: `int` arrays as `Nat → Int`, `set` arrays as `Nat → BitVec 64` (word
`k`; nauty's bit order, element `64 k + j` is the bit `63 - j`). It is the meeting point of the
Kraken proof of the assembly and the pure proof that it computes HexGraphIso's
`Hex.GraphIso.Nauty.targetcell` (`Pure*.lean`).

The entry guard `G` (work blocks too small: jump to the old `targetcell`) is not modelled.

Loops whose exit test includes a bound (`i < n`, `i < nnt`, `v1 < v2`, `w ≤ whi`) take a fuel
argument and stop when it runs out (callers pass at least the trip count). Loops whose exit
test is only `ptn[j] > level` (they rely on `ptn[n-1] ≤ level`) return `none` when the fuel
runs out with the loop still going; the pure proof shows that never happens.

Loops (design labels):
* `first`    F   `for (i = 0; i < n && ptn[i] <= level; ++i) {}`
* `cellEnd`  S (inner)  `while (ptn[i] > level) ++i;`
* `starts`   S   the starts of the nonsingleton cells into `workperm`
* `init`     I   `bucket[i] = 0; workperm[nnt + i] = lab[workperm[i]];`
* `pairRow`  P   the two-position row
* `wRange`   W1  the word range of the cell
* `wClear`   W2  `for (w = wlo; w <= whi; ++w) workset[w] = 0;`
* `wFill`    W3  `do ADDELEMENT(workset, lab[j]); while (ptn[j++] > level);`
* `winRow`   W4  the window row
* `winWords` W5  the word loop of one `(v1, v2)` pair
* `rows`     R   the rows `v2 = 1 .. nnt-1`
* `argmax`   A   the first greatest count
* `run`          the whole routine (after the guard)
-/

namespace Track3.Targetcell

/-- What `targetcell` only reads: `n`, `m`, `level`, `tc_level`, `hint`, the graph words (row `v`
is the words `g (m * v) .. g (m * v + m - 1)`) and the `lab`/`ptn` contents. -/
structure Par where
  n : Nat
  m : Nat
  level : Int
  tcLevel : Int
  hint : Int
  g : Nat → BitVec 64
  lab : Nat → Int
  ptn : Nat → Int

/-- What `targetcell` writes: naugraph.c's `workperm` (`n` entries), `bucket` (`n + 2`) and
`workset` (`m` words). All three are scratch: their final contents are don't-care. -/
structure St where
  workperm : Nat → Int
  bucket : Nat → Int
  ws : Nat → BitVec 64

/-- Pointwise update. -/
@[inline] def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

/-- `bit[c % 64]`. -/
@[inline] def bit (c : Nat) : BitVec 64 := (1#64 <<< 63) >>> (c % 64)

/-- `ADDELEMENT(a, c)`. -/
@[inline] def addElt (a : Nat → BitVec 64) (c : Nat) : Nat → BitVec 64 :=
  upd a (c / 64) (a (c / 64) ||| bit c)

/-- `ISELEMENT(a, c)`. -/
@[inline] def isElt (a : Nat → BitVec 64) (c : Nat) : Bool := a (c / 64) &&& bit c != 0

/-- `ISELEMENT(GRAPHROW(g, r, m), c)`. -/
@[inline] def adj (P : Par) (r c : Nat) : Bool := P.g (P.m * r + c / 64) &&& bit c != 0

/-! ## H, F -/

/-- H: `hint >= 0 && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level)`. -/
def hintOk (P : Par) : Prop :=
  P.hint ≥ 0 ∧ P.ptn P.hint.toNat > P.level ∧ (P.hint = 0 ∨ P.ptn (P.hint.toNat - 1) ≤ P.level)

instance (P : Par) : Decidable (hintOk P) := by unfold hintOk; infer_instance

/-- F: `for (i = 0; i < n && ptn[i] <= level; ++i) {}`, from `i`, at most `k` steps. -/
def first (P : Par) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => if i < P.n ∧ P.ptn i ≤ P.level then first P k (i + 1) else i

/-! ## S, I -/

/-- S (inner): `while (ptn[j] > level) ++j;`, from `j`, at most `k` steps; `none` if still
going after `k` steps. -/
def cellEnd (P : Par) : Nat → Nat → Option Nat
  | 0, j => if P.ptn j > P.level then none else some j
  | k + 1, j => if P.ptn j > P.level then cellEnd P k (j + 1) else some j

/-- S: `while (i < n) { if (ptn[i] > level) { workperm[nnt++] = i; while (ptn[i] > level) ++i; }
++i; }`, from `i` with `nnt` starts so far, at most `k` iterations. Returns `(nnt, workperm)`.
Run as `starts P P.n 0 0 s.workperm`. -/
def starts (P : Par) : Nat → Nat → Nat → (Nat → Int) → Option (Nat × (Nat → Int))
  | 0, i, nnt, wp => if i < P.n then none else some (nnt, wp)
  | k + 1, i, nnt, wp =>
    if i < P.n then
      if P.ptn i > P.level then
        match cellEnd P (P.n - i) i with
        | none => none
        | some j => starts P k (j + 1) (nnt + 1) (upd wp nnt (i : Int))
      else starts P k (i + 1) nnt wp
    else some (nnt, wp)

/-- I: `for (i = 0; i < nnt; ++i) { bucket[i] = 0; workperm[nnt + i] = lab[workperm[i]]; }`, from
`i`, at most `k` iterations. Run as `init P nnt nnt 0 s`. -/
def init (P : Par) (nnt : Nat) : Nat → Nat → St → St
  | 0, _, s => s
  | k + 1, i, s =>
    if i < nnt then
      init P nnt k (i + 1)
        { s with bucket := upd s.bucket i 0,
                 workperm := upd s.workperm (nnt + i) (P.lab (s.workperm i).toNat) }
    else s

/-! ## R: the rows -/

/-- P: the row `v2` of a two-position cell `{a, b}` (`a = lab[s]`, `b = lab[s+1]`):
`for (v1 = 0; v1 < v2; ++v1) { gp = g + m * workperm[nnt + v1];
d = (ISELEMENT(gp, a) != 0) != (ISELEMENT(gp, b) != 0); bucket[v1] += d; c2 += d; }`,
from `v1`, at most `k` iterations. Returns `(bucket, c2)`. -/
def pairRow (P : Par) (wp : Nat → Int) (nnt a b v2 : Nat) :
    Nat → Nat → (Nat → Int) → Int → (Nat → Int) × Int
  | 0, _, bk, c2 => (bk, c2)
  | k + 1, v1, bk, c2 =>
    if v1 < v2 then
      let r := (wp (nnt + v1)).toNat
      let d : Int := if adj P r a != adj P r b then 1 else 0
      pairRow P wp nnt a b v2 k (v1 + 1) (upd bk v1 (bk v1 + d)) (c2 + d)
    else (bk, c2)

/-- W1: `do { ++j; w = SETWD(lab[j]); if (w < wlo) wlo = w; if (w > whi) whi = w; }
while (ptn[j] > level);`, with `j` the position before the `++j`, at most `k` iterations.
Returns `(wlo, whi)`; `none` if still going after `k` iterations. Run as
`wRange P P.n s w0 w0` with `w0 = SETWD(lab[s])`. -/
def wRange (P : Par) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | k + 1, j, lo, hi =>
    let w := (P.lab (j + 1)).toNat / 64
    let lo := if w < lo then w else lo
    let hi := if w > hi then w else hi
    if P.ptn (j + 1) > P.level then wRange P k (j + 1) lo hi else some (lo, hi)

/-- W2: `for (w = wlo; w <= whi; ++w) workset[w] = 0;`, from `w`, at most `k` iterations.
Run as `wClear hi (hi + 1 - lo) lo ws`. -/
def wClear (hi : Nat) : Nat → Nat → (Nat → BitVec 64) → Nat → BitVec 64
  | 0, _, ws => ws
  | k + 1, w, ws => if w ≤ hi then wClear hi k (w + 1) (upd ws w 0) else ws

/-- W3: `do { ADDELEMENT(workset, lab[j]); } while (ptn[j++] > level);`, from `j`, at most `k`
iterations; `none` if still going after `k` iterations. Run as `wFill P P.n s ws`. -/
def wFill (P : Par) : Nat → Nat → (Nat → BitVec 64) → Option (Nat → BitVec 64)
  | 0, _, _ => none
  | k + 1, j, ws =>
    let ws := addElt ws (P.lab j).toNat
    if P.ptn j > P.level then wFill P k (j + 1) ws else some ws

/-- W5: `for (w = wlo; w <= whi; ++w) { s1 |= workset[w] & gp[w]; s2 |= workset[w] & ~gp[w]; }`
for `gp = GRAPHROW(g, r, m)`, from `w`, at most `k` iterations. Returns `(s1, s2)`. -/
def winWords (P : Par) (ws : Nat → BitVec 64) (r hi : Nat) :
    Nat → Nat → BitVec 64 → BitVec 64 → BitVec 64 × BitVec 64
  | 0, _, s1, s2 => (s1, s2)
  | k + 1, w, s1, s2 =>
    if w ≤ hi then
      let x := P.g (P.m * r + w)
      winWords P ws r hi k (w + 1) (s1 ||| (ws w &&& x)) (s2 ||| (ws w &&& ~~~x))
    else (s1, s2)

/-- W4: the window row `v2`: `for (v1 = 0; v1 < v2; ++v1) { gp = g + m * workperm[nnt + v1];
s1 = s2 = 0; W5; d = (s1 != 0 && s2 != 0); bucket[v1] += d; c2 += d; }`, from `v1`, at most
`k` iterations. Returns `(bucket, c2)`. -/
def winRow (P : Par) (wp : Nat → Int) (ws : Nat → BitVec 64) (nnt lo hi v2 : Nat) :
    Nat → Nat → (Nat → Int) → Int → (Nat → Int) × Int
  | 0, _, bk, c2 => (bk, c2)
  | k + 1, v1, bk, c2 =>
    if v1 < v2 then
      let r := (wp (nnt + v1)).toNat
      let s := winWords P ws r hi (hi + 1 - lo) lo 0 0
      let d : Int := if s.1 ≠ 0 ∧ s.2 ≠ 0 then 1 else 0
      winRow P wp ws nnt lo hi v2 k (v1 + 1) (upd bk v1 (bk v1 + d)) (c2 + d)
    else (bk, c2)

/-- R: `for (v2 = 1; v2 < nnt; ++v2) { s = workperm[v2]; c2 = 0; if (ptn[s+1] <= level) P
else { W1; W2; W3; W4 } bucket[v2] = c2; }`, from `v2`, at most `k` iterations. Run as
`rows P nnt nnt 1 s`. -/
def rows (P : Par) (nnt : Nat) : Nat → Nat → St → Option St
  | 0, _, s => some s
  | k + 1, v2, s =>
    if v2 < nnt then
      let st := (s.workperm v2).toNat
      if P.ptn (st + 1) ≤ P.level then
        let r := pairRow P s.workperm nnt (P.lab st).toNat (P.lab (st + 1)).toNat v2 v2 0
          s.bucket 0
        rows P nnt k (v2 + 1) { s with bucket := upd r.1 v2 r.2 }
      else
        let w0 := (P.lab st).toNat / 64
        match wRange P P.n st w0 w0 with
        | none => none
        | some (lo, hi) =>
          match wFill P P.n st (wClear hi (hi + 1 - lo) lo s.ws) with
          | none => none
          | some ws =>
            let r := winRow P s.workperm ws nnt lo hi v2 v2 0 s.bucket 0
            rows P nnt k (v2 + 1) { s with ws, bucket := upd r.1 v2 r.2 }
    else some s

/-! ## A and the whole routine -/

/-- A: `for (i = 1; i < nnt; ++i) if (bucket[i] > best) { v1 = i; best = bucket[i]; }`, from
`i`, at most `k` iterations. Run as `argmax bk nnt nnt 1 0 (bk 0)`. -/
def argmax (bk : Nat → Int) (nnt : Nat) : Nat → Nat → Nat → Int → Nat
  | 0, _, v1, _ => v1
  | k + 1, i, v1, best =>
    if i < nnt then
      if bk i > best then argmax bk nnt k (i + 1) i (bk i) else argmax bk nnt k (i + 1) v1 best
    else v1

/-- `t3_targetcell` after the guard, from the work-array contents `s`: the result and the final
work-array contents. -/
def run (P : Par) (s : St) : Option (Nat × St) :=
  if hintOk P then some (P.hint.toNat, s)
  else if P.level > P.tcLevel then
    let i := first P P.n 0
    some (if i = P.n then 0 else i, s)
  else
    match starts P P.n 0 0 s.workperm with
    | none => none
    | some (nnt, wp) =>
      if nnt = 0 then some (P.n, { s with workperm := wp })
      else
        let s := init P nnt nnt 0 { s with workperm := wp }
        match rows P nnt nnt 1 s with
        | none => none
        | some s => some ((s.workperm (argmax s.bucket nnt nnt 1 0 (s.bucket 0))).toNat, s)

end Track3.Targetcell
