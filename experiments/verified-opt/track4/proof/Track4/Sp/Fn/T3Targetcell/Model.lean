/-!
# The model of `t3s_targetcell`

Track 3's `t3s_targetcell` (`track3/asm/t3s.s`, design `track3/lead/sp-iter1-design.md`) is
nausparse.c's `targetcell_sg` with `bestcell_sg` in the form of the design's reference C (§3):
the scan caches each nonsingleton cell's first vertex `FIRST[c] = lab[START[c]]` in `work4`, only
`HITS` is zeroed, and the neighbour pass counts runs of consecutive hits of one cell in a register
(`HITS[cur] += run` when the cell changes). Nothing is unrolled.

This model mirrors the reference C loop by loop (one function per loop head, the design's labels),
on decoded memory contents: `int` arrays as `Nat → Int`, the `size_t` array `v` as `Nat → Nat`,
indexed by element. Layout (as in the asm and track 2's model):

* `w1`: `START = w1[0 ..]`, `SIZE = w1[n/2 ..]`;
* `w2`: `NNTCELL`;
* `w3`: `HITS = w3[0 ..]`, `STACK = w3[n/2 ..]`;
* `w4`: `FIRST`.

It is the meeting point of the Kraken proof of the assembly and the pure proof (`Pure*.lean`) that
it computes HexGraphIso's `Sparse.targetcell`.

Value conventions (what the registers hold, as integers):
* positions, `nnt`, `hc`, `h`, `t`, `run`, `ep` (an index into `e`) are `Nat`s; the asm holds them
  in 64-bit registers (`run` in `r11d`, 32-bit);
* values loaded with `movslq` (`lab`, `NNTCELL`, `FIRST`, `STACK`, `d`) are `Int`s: `c`, `cur`,
  `k`, `di`; an index from one of them is its `toNat`;
* `maxcnt` is an `Int` (starts at `-1`), `best` a `Nat`;
* the one 32-bit read-modify-write of memory, `addl %r11d, (%r9,%rbp,4)` (`HITS[cur] += run`), is
  wrapped by `i32`; the pure proof shows it never wraps.

Loops whose exit test is only `ptn[j] > level` (`fill`, and `scan` through it) take a fuel argument
and return `none` when it runs out with the loop still going (the pure proof shows that never
happens with fuel `n`). The other loops recurse on their remaining trip count, which is the value
the asm's loop counter has at the head (`t` is `rdx` in `N0`/`N`; `zero`, `kLoop`, `cellLoop`
take `nnt - i`, `hc - h`, `nnt - i`).

The entry guard `G` (work blocks too small: jump to the old `targetcell_sg`) is not modelled.

Loops (design labels):
* `first`    F  `for (i = 0; i < n && ptn[i] <= level; ++i) {}`
* `fill`     `.Lsc_fill`  `do { NNTCELL[lab[j]] = nnt; ++j; } while (ptn[j-1] > level);`
* `scan`     `.Lsc_S`     the scan
* `zero`     `.Lsc_Z`     `HITS[i] = 0` for `i < nnt`
* `n0Loop`   `.Lsc_N0`    up to the first nonsingleton neighbour
* `nLoop`    `.Lsc_N`     the run count
* `hitPhase` N0, `.Lsc_first`, N, `.Lsc_flush`
* `kLoop`    `.Lsc_K`     the stack pass
* `cellStep`, `cellLoop`  `.Lsc_C` .. `.Lsc_Cnext`
* `run`      the whole routine after the guard (H, F, B)
-/

namespace Track3.SpTargetcell

/-- What `t3s_targetcell` only reads: `n`, `level`, `tc_level`, `hint` (as the asm's
sign-extended values), the sparse graph's arrays `v` (`size_t`), `d`, `e` (`int`), and `lab`,
`ptn`. -/
structure Par where
  n : Nat
  level : Int
  tcLevel : Int
  hint : Int
  v : Nat → Nat
  d : Nat → Int
  e : Nat → Int
  lab : Nat → Int
  ptn : Nat → Int

/-- What `t3s_targetcell` writes: the contents of `work1` (`START`, `SIZE`), `work2` (`NNTCELL`),
`work3` (`HITS`, `STACK`) and `work4` (`FIRST`). -/
structure St where
  w1 : Nat → Int
  w2 : Nat → Int
  w3 : Nat → Int
  w4 : Nat → Int

/-- Pointwise update. -/
@[inline] def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

/-- A 32-bit `int` result (two's complement wrap). -/
@[inline] def i32 (v : Int) : Int := (BitVec.ofInt 32 v).toInt

/-! ## H, F -/

/-- H: `hint >= 0 && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level)`. -/
def hintOk (P : Par) : Prop :=
  P.hint ≥ 0 ∧ P.ptn P.hint.toNat > P.level ∧ (P.hint = 0 ∨ P.ptn (P.hint.toNat - 1) ≤ P.level)

instance (P : Par) : Decidable (hintOk P) := by unfold hintOk; infer_instance

/-- F (`.Lsc_F`): `for (i = 0; i < n && ptn[i] <= level; ++i) {}`, from `i`, at most `k` steps.
Run as `first P P.n 0`. -/
def first (P : Par) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => if i < P.n ∧ P.ptn i ≤ P.level then first P k (i + 1) else i

/-! ## S: the scan -/

/-- `.Lsc_fill`: `do { NNTCELL[lab[j]] = nnt; ++j; } while (ptn[j-1] > level);` from `j`, with
at most `k` rounds, on `NNTCELL` (`w2`). Returns the final `j` (one past the cell's end) and
`NNTCELL`; `none` if still going after `k` rounds. -/
def fill (P : Par) (nnt : Nat) : Nat → Nat → (Nat → Int) → Option (Nat × (Nat → Int))
  | 0, _, _ => none
  | k + 1, j, w2 =>
    let w2 := upd w2 (P.lab j).toNat (nnt : Int)
    if P.ptn j > P.level then fill P nnt k (j + 1) w2 else some (j + 1, w2)

/-- `.Lsc_S`: `do { if (ptn[i] > level) { START[nnt] = i; FIRST[nnt] = lab[i]; j = i;
.Lsc_fill; SIZE[nnt] = j - i; ++nnt; i = j; } else { NNTCELL[lab[i]] = n; ++i; } }
while (i < n);` from `i` with `nnt` cells so far, at most `k` rounds (each `fill` with fuel `n`).
The head test `i < n` is the asm's bottom test (true on entry, `n > 0`). Returns `nnt` and the
state. Run as `scan P P.n 0 0 s`. -/
def scan (P : Par) : Nat → Nat → Nat → St → Option (Nat × St)
  | 0, i, nnt, s => if i < P.n then none else some (nnt, s)
  | k + 1, i, nnt, s =>
    if i < P.n then
      if P.ptn i > P.level then
        let s := { s with w1 := upd s.w1 nnt (i : Int), w4 := upd s.w4 nnt (P.lab i) }
        match fill P nnt P.n i s.w2 with
        | none => none
        | some (j, w2) =>
          scan P k j (nnt + 1)
            { s with w2 := w2, w1 := upd s.w1 (P.n / 2 + nnt) ((j - i : Nat) : Int) }
      else scan P k (i + 1) nnt { s with w2 := upd s.w2 (P.lab i).toNat (P.n : Int) }
    else some (nnt, s)

/-! ## Z -/

/-- `.Lsc_Z`: `do { HITS[i] = 0; } while (++i < nnt);` from `i`, `k = nnt - i` rounds, on
`HITS` (`w3`). Run as `zero nnt 0 s.w3`. -/
def zero : Nat → Nat → (Nat → Int) → Nat → Int
  | 0, _, w3 => w3
  | k + 1, i, w3 => zero k (i + 1) (upd w3 i 0)

/-! ## C: one cell's count -/

/-- `.Lsc_N0`: `do { c = NNTCELL[*ep++]; if (c != n) goto first; } while (--t > 0);` with `t`
neighbours left at `e[ep]`. Returns `none` if all are singletons, else the first nonsingleton
neighbour's cell `c`, the count `t` left after it, and `ep` after it. -/
def n0Loop (P : Par) (w2 : Nat → Int) : Nat → Nat → Option (Int × Nat × Nat)
  | 0, _ => none
  | t + 1, ep =>
    let c := w2 (P.e ep).toNat
    if c ≠ (P.n : Int) then some (c, t, ep + 1) else n0Loop P w2 t (ep + 1)

/-- `.Lsc_N`: `do { c = NNTCELL[*ep++]; if (c != n) { if (c == cur) ++run; else {
HITS[cur] += run; cur = c; run = 1; if (HITS[c] == 0) STACK[hc++] = c; } } } while (--t > 0);`
with `t` neighbours left at `e[ep]`, on `(HITS/STACK, hc, cur, run)`. -/
def nLoop (P : Par) (w2 : Nat → Int) :
    Nat → Nat → (Nat → Int) → Nat → Int → Nat → (Nat → Int) × Nat × Int × Nat
  | 0, _, w3, hc, cur, run => (w3, hc, cur, run)
  | t + 1, ep, w3, hc, cur, run =>
    let c := w2 (P.e ep).toNat
    if c = (P.n : Int) then nLoop P w2 t (ep + 1) w3 hc cur run
    else if c = cur then nLoop P w2 t (ep + 1) w3 hc cur (run + 1)
    else
      let w3 := upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int)))
      if w3 c.toNat = 0 then nLoop P w2 t (ep + 1) (upd w3 (P.n / 2 + hc) c) (hc + 1) c 1
      else nLoop P w2 t (ep + 1) w3 hc c 1

/-- The hit pass of a cell whose first vertex has `t` neighbours at `e[ep]`: N0; then at the first
hit `c` (`.Lsc_first`) `STACK[0] = c; hc = 1; cur = c; run = 1;`, N on the `t'` neighbours left
(none: straight to the flush), and `.Lsc_flush` `HITS[cur] += run`. Returns `(HITS/STACK, hc)`
(`hc = 0`: no nonsingleton neighbour, `HITS` untouched). -/
def hitPhase (P : Par) (w2 w3 : Nat → Int) (t ep : Nat) : (Nat → Int) × Nat :=
  match n0Loop P w2 t ep with
  | none => (w3, 0)
  | some (c, t', ep') =>
    match nLoop P w2 t' ep' (upd w3 (P.n / 2) c) 1 c 1 with
    | (w3, hc, cur, run) => (upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))), hc)

/-- `.Lsc_K`: `do { c = STACK[h]; if (HITS[c] < SIZE[c]) ++cnt; HITS[c] = 0; } while (++h < hc);`
from `h`, `k = hc - h` rounds, on `(HITS/STACK, cnt)` (`SIZE = w1 + n/2`). Run as
`kLoop P w1 hc 0 (w3, 0)`. -/
def kLoop (P : Par) (w1 : Nat → Int) : Nat → Nat → (Nat → Int) × Nat → (Nat → Int) × Nat
  | 0, _, st => st
  | k + 1, h, (w3, cnt) =>
    let c := (w3 (P.n / 2 + h)).toNat
    let cnt := if w3 c < w1 (P.n / 2 + c) then cnt + 1 else cnt
    kLoop P w1 k (h + 1) (upd w3 c 0, cnt)

/-- The body of `.Lsc_C` for cell `i` after its stop test, on `(best, maxcnt)` and the state:
`k = FIRST[i]; di = d[k]; if (di > maxcnt) { ep = e + v[k]; hit pass; .Lsc_K0/.Lsc_K;
if (cnt > maxcnt) { best = i; maxcnt = cnt; } }`. -/
def cellStep (P : Par) (i : Nat) (bm : Nat × Int) (s : St) : (Nat × Int) × St :=
  let k := (s.w4 i).toNat
  let di := P.d k
  if di > bm.2 then
    let (w3, hc) := hitPhase P s.w2 s.w3 di.toNat (P.v k)
    let (w3, cnt) := kLoop P s.w1 hc 0 (w3, 0)
    let s := { s with w3 := w3 }
    if (cnt : Int) > bm.2 then ((i, (cnt : Int)), s) else (bm, s)
  else (bm, s)

/-- `.Lsc_C`: `do { if (maxcnt >= nnt) break; cellStep } while (++i < nnt);` from `i`,
`r = nnt - i` rounds, on `(best, maxcnt)` and the state. Run as
`cellLoop P nnt nnt 0 (0, -1) s`. -/
def cellLoop (P : Par) (nnt : Nat) : Nat → Nat → Nat × Int → St → (Nat × Int) × St
  | 0, _, bm, s => (bm, s)
  | r + 1, i, bm, s =>
    if bm.2 ≥ (nnt : Int) then (bm, s)
    else
      let (bm, s) := cellStep P i bm s
      cellLoop P nnt r (i + 1) bm s

/-! ## The routine -/

/-- `t3s_targetcell` after the guard, from the work-array contents `s`: the value returned in
`rax` (as an integer: `hint`, the F result, `n`, or `START[best]` as `movslq` loads it) and the
final work-array contents. `none` only if a fill runs out of fuel. -/
def run (P : Par) (s : St) : Option (Int × St) :=
  if hintOk P then some (P.hint, s)
  else if P.level > P.tcLevel then
    let i := first P P.n 0
    some (if i = P.n then 0 else (i : Int), s)
  else
    match scan P P.n 0 0 s with
    | none => none
    | some (nnt, s) =>
      if nnt = 0 then some ((P.n : Int), s)
      else
        let s := { s with w3 := zero nnt 0 s.w3 }
        match cellLoop P nnt nnt 0 (0, -1) s with
        | ((best, _), s) => some (s.w1 best, s)

end Track3.SpTargetcell
