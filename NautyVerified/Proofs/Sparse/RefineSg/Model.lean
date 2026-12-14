/-!
# The model of `refine_sg_pure`

`refine_sg_pure` (`c/opt/nausparse.c`, `experiments/hybrid/bench/sg_pure.py`) is
nausparse.c's `refine_sg` after its prologue (work arrays, marks, the scan of `active` into
`ACTIVE`) and its distance split: the `CELLSTART` scan (when `init` is set), the main loop
with both hit passes inlined, the sorts (Knuth's shellsort of `HITCELL`, sorttemplates.c's
`sortindirect` with its work stack in the struct) and the final `MASH`. On track 2 it is
replaced by `asm/refine_sg.S` (`experiments/hybrid`). Like `RefineCells.Model`, this file is
the meeting point of the C proof, the assembly proof and the proof against HexGraphIso's
`refineWith` (`Corr.lean`).

The model mirrors the C loop by loop on decoded contents: `int` and `short` arrays as
`Nat → Int`, `size_t` arrays as `Nat → Nat`, `set` arrays as `Nat → BitVec 64`, indexed
by element. `int` arithmetic that the domain does not bound (`++hits[j]`, `++numcells`)
wraps (`i32`), as in C's and the machine's semantics.

`Dom` is only what keeps every access in bounds by local reasoning: the sizes, `lab`,
`act` and (without `init`) `cst` within range, the rows within `e`, the last cell closed,
the marks' values. Three bounds need the global invariant of the refinement (a queue of
distinct cell starts; distinct hit cells; the sort's stack depth); the model checks them
and fails (`none`) instead: `nactive < n` at each push onto `act`, `hitcells < n` at each
write of `hcl`, and `top < 40` at each push onto `stk`. The model also fails if the main
loop or `sortindirect`'s loop does not stop within its fuel. Every other inner loop has
fuel that the local bounds make sufficient (a cell ends by `n - 1`, a scan is within its
segment). So when `run` succeeds, its result is what the C computes.

## Test coverage

`experiments/hybrid/bench/sg_model_test.sh` (see its header) builds the sparse program
with gcc from `c/opt/nausparse.c`, with `refine_sg_pure` called through a tracer
(`sg_trace.py`, `sg_trace.inc`) that dumps the struct scalars and all thirteen regions
before and after a call, and checks each dumped call with a compiled Lean checker
(`SgModelCheck.lean`): `Dom` holds on the decoded entry state, `run` succeeds (no guard
fails, no fuel runs out), and the returned `longcode` and every region's bytes equal the
C's. Calls with `n ≤ 100` go through `onBytes` itself; larger ones through `run` on the
decoded state with its functions tabulated after each splitter (extensionally the same,
and checked equal to `onBytes` on the small calls).

At freezing: 4637 calls checked, all equal, on the 52 `tests/fixtures` graphs, the
opt-bench sparse inputs with `n ≤ 1100` and `elen ≤ 200000` (bliss ag/cfi/mz, cfi,
circulant, cubic, grids, ...; the first 40 calls of each search, every 997th, and the
first 25 that take each rare path), and five generated inputs (`sg_rare_inputs.py`).
Paths covered (calls): `init` 2940 and the distance-split entry (`init = 0`) 1587;
singleton splitters 4027, nontrivial ones 3514; `mv1`/`mv2` wraparound 244/221; extra
fragments 1386 (bigpos exchange 442); `sortindirect`'s insertion sort 1067, partition
(`nn ≥ 11`) 310, median of nine (`nn ≥ 320`) 8; `n` up to 1206.

Found by the test: the caller passes the graph's `elen` (`nv_sg_arg.elen =
((sparsegraph*)g)->elen`), which the harness never sets (0), while `e` has `nde`
entries; the test's copy passes `nde`, and so must `c/opt/nausparse.c` (`SparseGraphAt`
knows `nde`). Fixed in the draft model: `int` wrap of `++hits[j]` and `++numcells`, the
three global-invariant bounds as checked failures, `sortindirect`'s loop failing on
exhausted fuel, `CELLSTART` in range in `Dom` when not `init`, and `numcells` dropped
from `Dom`.
-/

namespace NautyVerified.Sparse.RefineSg

/-- The inputs `refine_sg_pure` only reads: the scalar fields and the graph. -/
structure Par where
  n : Nat
  m : Nat
  level : Int
  init : Bool
  vm1sz : Nat
  vm2sz : Nat
  elen : Nat
  v : Nat → Nat
  d : Nat → Int
  e : Nat → Int

/-- The contents `refine_sg_pure` reads and writes, with the scalars it carries in
registers (`nactive`, `longcode`); `numcells`, `mv1`, `mv2` and `stk` are the struct's
written fields. -/
structure St where
  lab : Nat → Int
  ptn : Nat → Int
  active : Nat → BitVec 64
  cst : Nat → Int
  act : Nat → Int
  hits : Nat → Int
  hcl : Nat → Int
  vm1 : Nat → Int
  vm2 : Nat → Int
  stk : Nat → Int
  numcells : Int
  mv1 : Int
  mv2 : Int
  nactive : Nat
  longcode : Nat

/-- Pointwise update. -/
@[inline] def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j = i then x else f j

/-- An `int` result: `x` reduced into `[-2^31, 2^31)`. -/
@[inline] def i32 (x : Int) : Int := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- `MASH(l, i)` on a `long` `l ≥ 0` and an `int` `i`: the low 15 bits of `(l ^ 0o65435) + i`. -/
@[inline] def mash (l : Nat) (i : Int) : Nat := ((((l ^^^ 27421 : Nat) : Int) + i) % 32768).toNat

/-- `NV_SGBIT(c)` within its word `c / 64`. -/
@[inline] def bit (c : Nat) : BitVec 64 := (1#64 <<< 63) >>> (c % 64)

@[inline] def addElt (a : Nat → BitVec 64) (c : Nat) : Nat → BitVec 64 :=
  upd a (c / 64) (a (c / 64) ||| bit c)

@[inline] def delElt (a : Nat → BitVec 64) (c : Nat) : Nat → BitVec 64 :=
  upd a (c / 64) (a (c / 64) &&& ~~~bit c)

@[inline] def isElt (a : Nat → BitVec 64) (c : Nat) : Bool := a (c / 64) &&& bit c != 0

/-- `NAUTY_INFINITY`. -/
def infinity : Int := 2000000002

/-- `x[p] <-> x[q]`. -/
@[inline] def swap (x : Nat → Int) (p q : Nat) : Nat → Int := upd (upd x p (x q)) q (x p)

/-- `NV_SGADD(x); act[nactive++] = x;`, checking `nactive < n`. -/
@[inline] def enqueue (P : Par) (s : St) (x : Nat) : Option St :=
  if s.nactive < P.n then
    some { s with active := addElt s.active x, act := upd s.act s.nactive x, nactive := s.nactive + 1 }
  else none

/-! ## `CELLSTART` -/

/-- `do { cst[lab[i]] = s; } while (ptn[i++] > level);`, at most `k` steps; the new `i`. -/
def startRun (P : Par) (lab ptn : Nat → Int) (s : Int) : Nat → Nat → (Nat → Int) → Nat × (Nat → Int)
  | 0, i, cst => (i, cst)
  | k + 1, i, cst =>
    let cst := upd cst (lab i).toNat s
    if ptn i > P.level then startRun P lab ptn s k (i + 1) cst else (i + 1, cst)

/-- `for (i = j; i < n; )`, at most `k` cells. -/
def starts (P : Par) (lab ptn : Nat → Int) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, cst => cst
  | k + 1, i, cst =>
    if i < P.n then
      if ptn i ≤ P.level then starts P lab ptn k (i + 1) (upd cst (lab i).toNat P.n)
      else
        let r := startRun P lab ptn i (P.n - i) i cst
        starts P lab ptn k r.1 r.2
    else cst

/-! ## The marks -/

/-- `if (mv++ >= 32000) { for (ij = 0; ij < sz; ++ij) vm[ij] = 0; mv = 1; }`. -/
def resetMarks (sz : Nat) (vm : Nat → Int) (mv : Int) : (Nat → Int) × Int :=
  if mv ≥ 32000 then (fun i => if i < sz then 0 else vm i, 1) else (vm, mv + 1)

/-! ## The hit passes; `hc` is `hitcells` -/

/-- The trivial pass over `k` neighbours from `e[p]`. -/
def trivHits (P : Par) : Nat → Nat → St × Nat → Option (St × Nat)
  | 0, _, st => some st
  | k + 1, p, (s, hc) =>
    let j := (P.e p).toNat
    let s := { s with vm2 := upd s.vm2 j s.mv2 }
    let c : Int := s.cst j
    if c ≠ (P.n : Int) ∧ s.vm1 c.toNat ≠ s.mv1 then
      if hc < P.n then
        trivHits P k (p + 1) ({ s with vm1 := upd s.vm1 c.toNat s.mv1, hcl := upd s.hcl hc c }, hc + 1)
      else none
    else trivHits P k (p + 1) (s, hc)

/-- `do { hits[lab[k]] = 0; } while (ptn[k++] > level);`, at most `f` steps. -/
def zeroCell (P : Par) (lab ptn : Nat → Int) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, hits => hits
  | f + 1, k, hits =>
    let hits := upd hits (lab k).toNat 0
    if ptn k > P.level then zeroCell P lab ptn f (k + 1) hits else hits

/-- The nontrivial pass over `k` neighbours from `e[p]`. -/
def rowHits (P : Par) : Nat → Nat → St × Nat → Option (St × Nat)
  | 0, _, st => some st
  | k + 1, p, (s, hc) =>
    let j := (P.e p).toNat
    let c : Int := s.cst j
    if c = (P.n : Int) then rowHits P k (p + 1) (s, hc) else
    if s.vm1 c.toNat ≠ s.mv1 then
      if hc < P.n then
        let s := { s with vm1 := upd s.vm1 c.toNat s.mv1, hcl := upd s.hcl hc c,
                          hits := zeroCell P s.lab s.ptn (P.n - c.toNat) c.toNat s.hits }
        rowHits P k (p + 1) ({ s with hits := upd s.hits j (i32 (s.hits j + 1)) }, hc + 1)
      else none
    else rowHits P k (p + 1) ({ s with hits := upd s.hits j (i32 (s.hits j + 1)) }, hc)

/-- `do { row of lab[isplit] } while (ptn[isplit++] > level);`, at most `f` members. -/
def cellHits (P : Par) : Nat → Nat → St × Nat → Option (St × Nat)
  | 0, _, st => some st
  | f + 1, i, (s, hc) =>
    let x := (s.lab i).toNat
    match rowHits P (P.d x).toNat (P.v x) (s, hc) with
    | none => none
    | some st => if st.1.ptn i > P.level then cellHits P f (i + 1) st else some st

/-! ## Knuth's shellsort of `hcl[0..len-1]` -/

/-- `for (j = i; j >= h && x[j-h] > v; j -= h) x[j] = x[j-h];`, at most `f` steps. -/
def shellShift (h : Nat) (v : Int) : Nat → Nat → (Nat → Int) → Nat × (Nat → Int)
  | 0, j, x => (j, x)
  | f + 1, j, x => if j ≥ h ∧ x (j - h) > v then shellShift h v f (j - h) (upd x j (x (j - h))) else (j, x)

/-- `for (i = h; i < len; ++i) { ... }`, from `i`, at most `f` steps. -/
def shellPass (h len : Nat) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, x => x
  | f + 1, i, x =>
    if i < len then
      let r := shellShift h (x i) (i / h + 1) i x
      shellPass h len f (i + 1) (upd r.2 r.1 (x i))
    else x

/-- `h = 1; while (h < len / 3) h = 3 * h + 1;`, at most `f` steps. -/
def shellStart (len : Nat) : Nat → Nat → Nat
  | 0, h => h
  | f + 1, h => if h < len / 3 then shellStart len f (3 * h + 1) else h

/-- `for (; h > 0; h = h / 3) pass`, at most `f` passes. -/
def shellPasses (len : Nat) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, x => x
  | f + 1, h, x => if h > 0 then shellPasses len f (h / 3) (shellPass h len len h x) else x

def shellsort (x : Nat → Int) (len : Nat) : Nat → Int :=
  shellPasses len (len + 1) (shellStart len len 1) x

/-! ## The trivial division of one hit cell `v1` -/

/-- `do { lj = lab[j]; if marked hits[k++] = lj; else lab[v2++] = lj; } while (ptn[j++] > level);`
State `(lab, hits, v2, k)`; returns it with the final `j`. -/
def trivScan (P : Par) (ptn vm2 : Nat → Int) (mv2 : Int) :
    Nat → Nat → (Nat → Int) × (Nat → Int) × Nat × Nat → ((Nat → Int) × (Nat → Int) × Nat × Nat) × Nat
  | 0, j, st => (st, j)
  | f + 1, j, (lab, hits, v2, k) =>
    let lj := lab j
    let st := if vm2 lj.toNat = mv2 then (lab, upd hits k lj, v2, k + 1) else (upd lab v2 lj, hits, v2 + 1, k)
    if ptn j > P.level then trivScan P ptn vm2 mv2 f (j + 1) st else (st, j + 1)

/-- `while (--k >= 0) { j = hits[k]; cst[j] = v2; lab[v3++] = j; }`. -/
def trivBack (hits : Nat → Int) (v2 : Int) : Nat → Nat → (Nat → Int) × (Nat → Int) → (Nat → Int) × (Nat → Int)
  | 0, _, st => st
  | k + 1, v3, (lab, cst) =>
    let j := hits k
    trivBack hits v2 k (v3 + 1) (upd lab v3 j, upd cst j.toNat v2)

/-- Push the smaller of two fragments `v1`, `v2` (`v3` ends the second) onto the queue. -/
def pushSmaller (P : Par) (v1 v2 v3 : Nat) (s : St) : Option St :=
  enqueue P s (if v2 - v1 ≤ v3 - v2 ∧ !isElt s.active v1 then v1 else v2)

def trivCell (P : Par) (v1 : Nat) (s : St) : Option St :=
  let s := { s with longcode := mash s.longcode v1 }
  let ((lab, hits, v2, k), _) := trivScan P s.ptn s.vm2 s.mv2 (P.n - v1) v1 (s.lab, s.hits, v1, 0)
  let s := { s with lab, hits, longcode := mash s.longcode k }
  let (lab, cst) := trivBack hits v2 k v2 (s.lab, s.cst)
  let v3 := v2 + k
  let s := { s with lab, cst }
  if v2 ≠ v3 ∧ v2 ≠ v1 then
    let s := { s with numcells := i32 (s.numcells + 1) }
    let s := if v2 = v1 + 1 then { s with cst := upd s.cst (s.lab v1).toNat P.n } else s
    let s := if v3 = v2 + 1 then { s with cst := upd s.cst (s.lab v2).toNat P.n } else s
    let s := { s with ptn := upd s.ptn (v2 - 1) P.level, longcode := mash s.longcode v2 }
    pushSmaller P v1 v2 v3 s
  else some s

/-! ## `sortindirect(lab + x, hits, len)`, sorttemplates.c's algorithm

`stk[2t]`, `stk[2t+1]` hold the `t`th pending `(offset in lab, length)`. -/

/-- The C's `NV_SGMED3`. -/
def med3 (a b c : Int) : Int :=
  if a ≤ b then (if b ≤ c then b else if c ≤ a then a else c)
  else (if a ≤ c then a else if c ≤ b then b else c)

/-- The insertion sort's inner loop at `x0 + j`, key `t`: `for (j = i; y[x0[j-1]] > t; )
{ x0[j] = x0[j-1]; if (--j == 0) break; }`. -/
def insShift (y : Nat → Int) (x0 : Nat) (t : Int) : Nat → Nat → (Nat → Int) → Nat × (Nat → Int)
  | 0, j, lab => (j, lab)
  | f + 1, j, lab =>
    if y (lab (x0 + j - 1)).toNat > t then
      let lab := upd lab (x0 + j) (lab (x0 + j - 1))
      if j - 1 = 0 then (0, lab) else insShift y x0 t f (j - 1) lab
    else (j, lab)

/-- `for (i = 1; i < nn; ++i)`, from `i`. -/
def insSort (y : Nat → Int) (x0 nn : Nat) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, lab => lab
  | f + 1, i, lab =>
    if i < nn then
      let t1 := lab (x0 + i)
      let r := insShift y x0 (y t1.toNat) i i lab
      insSort y x0 nn f (i + 1) (upd r.2 (x0 + r.1) t1)
    else lab

/-- The pivot of `lab[x0..x0+nn-1]`, `nn >= 11`. -/
def pivot (y lab : Nat → Int) (x0 nn : Nat) : Int :=
  let k := fun i => y (lab (x0 + i)).toNat
  if nn < 320 then med3 (k 0) (k (nn / 2)) (k (nn - 1))
  else med3 (med3 (k 0) (k 1) (k 2)) (med3 (k (nn / 2 - 1)) (k (nn / 2)) (k (nn / 2 + 1)))
    (med3 (k (nn - 3)) (k (nn - 2)) (k (nn - 1)))

/-- The partition's state: `lab` and the cursors `xa xb xc xd` as signed offsets from `x0`. -/
structure Part where
  lab : Nat → Int
  xa : Int
  xb : Int
  xc : Int
  xd : Int

/-- `while (xb <= xc && y[*xb] <= v) { if (y[*xb] == v) { swap(*xa, *xb); ++xa; } ++xb; }` -/
def scanL (y : Nat → Int) (x0 : Nat) (v : Int) : Nat → Part → Part
  | 0, p => p
  | f + 1, p =>
    if p.xb ≤ p.xc then
      let kb := y (p.lab (x0 + p.xb.toNat)).toNat
      if kb ≤ v then
        let p := if kb = v then { p with lab := swap p.lab (x0 + p.xa.toNat) (x0 + p.xb.toNat), xa := p.xa + 1 } else p
        scanL y x0 v f { p with xb := p.xb + 1 }
      else p
    else p

/-- `while (xc >= xb && y[*xc] >= v) { if (y[*xc] == v) { swap(*xc, *xd); --xd; } --xc; }` -/
def scanR (y : Nat → Int) (x0 : Nat) (v : Int) : Nat → Part → Part
  | 0, p => p
  | f + 1, p =>
    if p.xc ≥ p.xb then
      let kc := y (p.lab (x0 + p.xc.toNat)).toNat
      if kc ≥ v then
        let p := if kc = v then { p with lab := swap p.lab (x0 + p.xc.toNat) (x0 + p.xd.toNat), xd := p.xd - 1 } else p
        scanR y x0 v f { p with xc := p.xc - 1 }
      else p
    else p

/-- `for (;;) { scanL; scanR; if (xb > xc) break; swap(*xb, *xc); ++xb; --xc; }` -/
def partLoop (y : Nat → Int) (x0 nn : Nat) (v : Int) : Nat → Part → Part
  | 0, p => p
  | f + 1, p =>
    let p := scanR y x0 v nn (scanL y x0 v nn p)
    if p.xb > p.xc then p
    else partLoop y x0 nn v f
      { p with lab := swap p.lab (x0 + p.xb.toNat) (x0 + p.xc.toNat), xb := p.xb + 1, xc := p.xc - 1 }

/-- `k` swaps of `p + i` with `q + i`, `i` ascending. -/
def swapRun (p q : Nat) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, lab => lab
  | k + 1, i, lab => swapRun p q k (i + 1) (swap lab (p + i) (q + i))

/-- `stk[2*top] = off; stk[2*top+1] = len; ++top;`, checking `top < 40`. -/
@[inline] def push (stk : Nat → Int) (top : Nat) (off len : Int) : Option ((Nat → Int) × Nat) :=
  if top < 40 then some (upd (upd stk (2 * top) off) (2 * top + 1) len, top + 1) else none

/-- `if (len > 1) push`. -/
@[inline] def pushIf (st : Option ((Nat → Int) × Nat)) (off len : Int) : Option ((Nat → Int) × Nat) :=
  match st with
  | none => none
  | some (stk, top) => if len > 1 then push stk top off len else some (stk, top)

/-- One partition step of `lab[x0..x0+nn-1]`, `nn >= 11`, after its pop (`top` entries
left): the new `lab`, `stk` and `top`. -/
def partStep (y : Nat → Int) (x0 nn : Nat) (lab stk : Nat → Int) (top : Nat) :
    Option ((Nat → Int) × (Nat → Int) × Nat) :=
  let v := pivot y lab x0 nn
  let p := partLoop y x0 nn v (nn + 1) ⟨lab, 0, 0, nn - 1, nn - 1⟩
  let sa := p.xa
  let ba := p.xb - p.xa
  let s := if ba > sa then sa else ba
  let lab := swapRun x0 (x0 + (p.xb - s).toNat) s.toNat 0 p.lab
  let sd := p.xd
  let dc := p.xd - p.xc
  let s := if dc > (nn : Int) - 1 - sd then (nn : Int) - 1 - sd else dc
  let lab := swapRun (x0 + p.xb.toNat) (x0 + nn - s.toNat) s.toNat 0 lab
  let right : Int := (x0 : Int) + ((nn : Int) - dc)
  let st :=
    if ba > dc then pushIf (pushIf (some (stk, top)) x0 ba) right dc
    else pushIf (pushIf (some (stk, top)) right dc) x0 ba
  st.map fun (stk, top) => (lab, stk, top)

/-- `while (top > 0) { --top; pop; insertion sort or partition }`, at most `f` pops; `none`
if the fuel runs out. -/
def sortLoop (y : Nat → Int) : Nat → (Nat → Int) × (Nat → Int) × Nat → Option ((Nat → Int) × (Nat → Int))
  | _, (lab, stk, 0) => some (lab, stk)
  | 0, (_, _, _ + 1) => none
  | f + 1, (lab, stk, t + 1) =>
    let x0 := (stk (2 * t)).toNat
    let nn := (stk (2 * t + 1)).toNat
    if nn < 11 then sortLoop y f (insSort y x0 nn nn 1 lab, stk, t)
    else match partStep y x0 nn lab stk t with
      | none => none
      | some st => sortLoop y f st

/-- `sortindirect(lab + x, y, len)`: the new `lab` and `stk`. -/
def sortIndirect (y lab stk : Nat → Int) (x len : Nat) : Option ((Nat → Int) × (Nat → Int)) :=
  if len > 1 then sortLoop y (2 * len + 1) (lab, upd (upd stk 0 x) 1 len, 1) else some (lab, stk)

/-! ## The nontrivial division of one hit cell `v1` -/

/-- `while (ptn[v2-1] > level && hits[lab[v2]] == w1) ++v2;`, at most `f` steps. -/
def sameRun (P : Par) (lab ptn hits : Nat → Int) (w1 : Int) : Nat → Nat → Nat
  | 0, v2 => v2
  | f + 1, v2 => if ptn (v2 - 1) > P.level ∧ hits (lab v2).toNat = w1 then sameRun P lab ptn hits w1 f (v2 + 1) else v2

/-- The partition of a cell's members by hit count: state `(lab, v1, v2, v3, w1, w2)`. -/
structure Div where
  lab : Nat → Int
  v1 : Nat
  v2 : Nat
  v3 : Nat
  w1 : Int
  w2 : Int

/-- The `do ... while (ptn[j++] > level)` loop of the division from `j`; the final `j`. -/
def divScan (P : Par) (ptn hits : Nat → Int) : Nat → Nat → Div → Div × Nat
  | 0, j, s => (s, j)
  | f + 1, j, s =>
    let lj := s.lab j
    let w3 := hits lj.toNat
    let s :=
      if w3 = s.w1 then
        let lab := upd s.lab j (s.lab s.v3)
        let lab := upd lab s.v3 (lab s.v2)
        { s with lab := upd lab s.v2 lj, v2 := s.v2 + 1, v3 := s.v3 + 1 }
      else if w3 = s.w2 then
        { s with lab := upd (upd s.lab j (s.lab s.v3)) s.v3 lj, v3 := s.v3 + 1 }
      else if w3 < s.w1 then
        let lab := upd s.lab j (s.lab s.v2)
        let lab := upd lab s.v2 (lab s.v1)
        { s with lab := upd lab s.v1 lj, v3 := s.v2 + 1, v2 := s.v1 + 1, w2 := s.w1, w1 := w3 }
      else if w3 < s.w2 then
        { s with lab := upd (upd s.lab j (s.lab s.v2)) s.v2 lj, v3 := s.v2 + 1, w2 := w3 }
      else s
    if ptn j > P.level then divScan P ptn hits f (j + 1) s else (s, j + 1)

/-- `for (k = v2; k < v3; ++k) cst[lab[k]] = v2;`, from `k`, at most `f` steps. -/
def setRun (lab : Nat → Int) (v2 v3 : Nat) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, cst => cst
  | f + 1, k, cst => if k < v3 then setRun lab v2 v3 f (k + 1) (upd cst (lab k).toNat v2) else cst

/-- `for (k = l; k < j-1 && hits[lab[k+1]] == w3; ++k) cst[lab[k+1]] = l;` -/
def fragRun (lab hits : Nat → Int) (jm1 : Nat) (l : Nat) (w3 : Int) : Nat → Nat → (Nat → Int) → Nat × (Nat → Int)
  | 0, k, cst => (k, cst)
  | f + 1, k, cst =>
    if k < jm1 ∧ hits (lab (k + 1)).toNat = w3 then fragRun lab hits jm1 l w3 f (k + 1) (upd cst (lab (k + 1)).toNat l)
    else (k, cst)

/-- `for (k = v3-1; k < j-1;) { ... }` over the extra fragments: state `(s, k, bigsize, bigpos)`. -/
def frags (P : Par) (jm1 : Nat) : Nat → St × Nat × Int × Int → Option (St × Nat × Int × Int)
  | 0, st => some st
  | f + 1, (s, k, bigsize, bigpos) =>
    if k < jm1 then
      let l := k + 1
      let s := { s with ptn := upd s.ptn k P.level, numcells := i32 (s.numcells + 1) }
      match enqueue P s l with
      | none => none
      | some s =>
        let w3 := s.hits (s.lab l).toNat
        let s := { s with longcode := mash s.longcode w3 }
        let (k, cst) := fragRun s.lab s.hits jm1 l w3 (jm1 - l) l s.cst
        let size : Int := (k : Int) - l + 1
        let s := { s with cst := upd cst (s.lab l).toNat (if size = 1 then P.n else l) }
        let (bigsize, bigpos) := if size ≠ 1 ∧ size > bigsize then (size, (s.nactive : Int) - 1) else (bigsize, bigpos)
        frags P jm1 f (s, k, bigsize, bigpos)
    else some (s, k, bigsize, bigpos)

/-- Fragments `v1..v2-1`, `v2..v3-1` and the extra ones `v3..j-1`, after the cell split. -/
def extra (P : Par) (v1 v2 v3 j : Nat) (s : St) : Option St :=
  let s := { s with longcode := mash s.longcode v3 }
  match sortIndirect s.hits s.lab s.stk v3 (j - v3) with
  | none => none
  | some (lab, stk) =>
  match enqueue P { s with lab, stk } v2 with
  | none => none
  | some s =>
  let (bigpos, bigsize, s) :=
    if v2 - v1 ≥ v3 - v2 then ((-1 : Int), ((v2 - v1 : Nat) : Int), s)
    else (((s.nactive : Int) - 1), ((v3 - v2 : Nat) : Int), { s with longcode := mash s.longcode (v3 - v2 : Nat) })
  match frags P (j - 1) (j - v3) (s, v3 - 1, bigsize, bigpos) with
  | none => none
  | some (s, _, _, bigpos) =>
  if bigpos ≥ 0 ∧ !isElt s.active v1 then
    let a := delElt s.active (s.act bigpos.toNat).toNat
    some { s with active := addElt a v1, act := upd s.act bigpos.toNat v1 }
  else some s

def ntCell (P : Par) (v1 : Nat) (s : St) : Option St :=
  let w1 := s.hits (s.lab v1).toNat
  let s := { s with longcode := mash s.longcode v1 }
  let v2 := sameRun P s.lab s.ptn s.hits w1 (P.n - v1) (v1 + 1)
  if s.ptn (v2 - 1) ≤ P.level then some s else
  let (r, j) := divScan P s.ptn s.hits (P.n - v2) v2 ⟨s.lab, v1, v2, v2, w1, infinity⟩
  let s := { s with lab := r.lab, longcode := mash (mash s.longcode r.w1) r.v2 }
  let v1 := r.v1; let v2 := r.v2; let v3 := r.v3
  if j = v2 then some s else
  let s := if v2 = v1 + 1 then { s with cst := upd s.cst (s.lab v1).toNat P.n } else s
  let s := if v3 = v2 + 1 then { s with cst := upd s.cst (s.lab v2).toNat P.n }
    else { s with cst := setRun s.lab v2 v3 (v3 - v2) v2 s.cst }
  let s := { s with numcells := i32 (s.numcells + 1), ptn := upd s.ptn (v2 - 1) P.level }
  if j = v3 then pushSmaller P v1 v2 v3 s else extra P v1 v2 v3 j s

/-- The division over `hcl[i..hc-1]`. -/
def divide (P : Par) (triv : Bool) : Nat → Nat → Nat → St → Option St
  | 0, _, _, s => some s
  | f + 1, i, hc, s =>
    if i < hc then
      let v1 := (s.hcl i).toNat
      match (if triv then trivCell P v1 s else ntCell P v1 s) with
      | none => none
      | some s => divide P triv f (i + 1) hc s
    else some s

/-! ## The main loop -/

/-- `for (i = 0; i < nactive && i < 10; ++i) if (ptn[act[i]] <= level) break;` -/
def firstTrivial (P : Par) (s : St) : Option Nat :=
  ((List.range (min s.nactive 10)).find? fun i => s.ptn (s.act i).toNat ≤ P.level)

/-- One splitter. -/
def step (P : Par) (s : St) : Option St :=
  let (isplit, triv, s) :=
    match firstTrivial P s with
    | some i => ((s.act i).toNat, true, { s with act := upd s.act i (s.act (s.nactive - 1)), nactive := s.nactive - 1 })
    | none =>
      let isplit := (s.act (s.nactive - 1)).toNat
      (isplit, decide (s.ptn isplit ≤ P.level), { s with nactive := s.nactive - 1 })
  let s := { s with active := delElt s.active isplit, longcode := mash s.longcode isplit }
  let (vm1, mv1) := resetMarks P.vm1sz s.vm1 s.mv1
  let s := { s with vm1, mv1 }
  let hits :=
    if triv then
      let (vm2, mv2) := resetMarks P.vm2sz s.vm2 s.mv2
      let s := { s with vm2, mv2 }
      let x := (s.lab isplit).toNat
      trivHits P (P.d x).toNat (P.v x) (s, 0)
    else cellHits P (P.n - isplit) isplit (s, 0)
  match hits with
  | none => none
  | some (s, hc) =>
    let s := { s with hcl := shellsort s.hcl hc, longcode := mash s.longcode hc }
    divide P triv hc 0 hc s

/-- `while (nactive > 0 && numcells < n) step`, at most `f` steps; `none` if the fuel runs
out. -/
def mainLoop (P : Par) : Nat → St → Option St
  | 0, s => if s.nactive > 0 ∧ s.numcells < P.n then none else some s
  | f + 1, s =>
    if s.nactive > 0 ∧ s.numcells < P.n then
      match step P s with
      | none => none
      | some s => mainLoop P f s
    else some s

/-- The domain of the model, on the entry contents: what keeps every access in bounds by
local reasoning (see the module docstring). -/
structure Dom (P : Par) (s : St) : Prop where
  n_pos : 0 < P.n
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  last : s.ptn (P.n - 1) ≤ P.level
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  /-- With `lab`'s bound, `lab` is a permutation of `[0, n)`; `CELLSTART` then covers every vertex. -/
  lab_inj : ∀ i < P.n, ∀ j < P.n, s.lab i = s.lab j → i = j
  rows : ∀ x < P.n, P.v x + (P.d x).toNat ≤ P.elen ∧
    ∀ p < (P.d x).toNat, 0 ≤ P.e (P.v x + p) ∧ P.e (P.v x + p) < P.n
  cst : P.init = false → ∀ i < P.n, 0 ≤ s.cst i ∧ s.cst i ≤ P.n
  vm1sz : P.n ≤ P.vm1sz
  vm2sz : P.n ≤ P.vm2sz
  mv1 : 1 ≤ s.mv1 ∧ s.mv1 ≤ 32000
  mv2 : 1 ≤ s.mv2 ∧ s.mv2 ≤ 32000
  nactive : s.nactive ≤ P.n
  act : ∀ i < s.nactive, 0 ≤ s.act i ∧ s.act i < P.n
  longcode : s.longcode < 2 ^ 31

instance (P : Par) (s : St) : Decidable (Dom P s) :=
  if h : 0 < P.n ∧ P.n ≤ 64 * P.m ∧ 64 * P.m < 2 ^ 31 ∧ s.ptn (P.n - 1) ≤ P.level ∧
      (∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n) ∧
      (∀ i < P.n, ∀ j < P.n, s.lab i = s.lab j → i = j) ∧
      (∀ x < P.n, P.v x + (P.d x).toNat ≤ P.elen ∧
        ∀ p < (P.d x).toNat, 0 ≤ P.e (P.v x + p) ∧ P.e (P.v x + p) < P.n) ∧
      (P.init = false → ∀ i < P.n, 0 ≤ s.cst i ∧ s.cst i ≤ P.n) ∧
      P.n ≤ P.vm1sz ∧ P.n ≤ P.vm2sz ∧ (1 ≤ s.mv1 ∧ s.mv1 ≤ 32000) ∧ (1 ≤ s.mv2 ∧ s.mv2 ≤ 32000) ∧
      s.nactive ≤ P.n ∧ (∀ i < s.nactive, 0 ≤ s.act i ∧ s.act i < P.n) ∧ s.longcode < 2 ^ 31 then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_le, d.m_lt, d.last, d.lab, d.lab_inj, d.rows, d.cst, d.vm1sz, d.vm2sz,
      d.mv1, d.mv2, d.nactive, d.act, d.longcode⟩

/-- `refine_sg_pure`: `CELLSTART` if `init`, then the main loop and the final `MASH`.
The main loop runs at most `nactive + n` splitters: each takes an entry off the queue,
and an entry is only added with a new cell boundary (`ptn[x] = level` where `ptn[x] >
level`, `x < n - 1`). -/
def run (P : Par) (s : St) : Option St :=
  if Dom P s then
    let s := if P.init then { s with cst := starts P s.lab s.ptn P.n 0 s.cst } else s
    (mainLoop P (s.nactive + P.n + 1) s).map fun s => { s with longcode := mash s.longcode s.numcells }
  else none

/-! ## Bytes

The regions, as byte lists (each byte a `Nat` below 256), in the order the external
semantics lists them: `lab`, `ptn` (`4n`), `active` (`8m`), `v` (`8n`, read), `d` (`4n`,
read), `e` (`4 elen`, read), `cst`, `act`, `hits`, `hcl` (`4n`), `vm1` (`2 vm1sz`), `vm2`
(`2 vm2sz`) and the struct's `numcells`, `mv1`, `mv2`, `stk`, `bm` (`12 + 320 + 512`).

`bm` is scratch for the asm's bitmap sort, which the model does not use: `decode` fails
unless its 512 bytes are zero, and `encode` gives them back unchanged. -/

/-- Little-endian value of a byte list. -/
def le : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * le bs

/-- The unsigned `w`-byte value at element `i`. -/
def uAt (w : Nat) (bs : List Nat) (i : Nat) : Nat := le ((bs.drop (w * i)).take w)

/-- The signed `w`-byte value at element `i`. -/
def sAt (w : Nat) (bs : List Nat) (i : Nat) : Int :=
  let u := uAt w bs i
  if u < 2 ^ (8 * w - 1) then u else (u : Int) - 2 ^ (8 * w)

def wordAt (bs : List Nat) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (uAt 8 bs k)

/-- The `w` little-endian bytes of `v`. -/
def leBytes (w v : Nat) : List Nat := (List.range w).map fun j => v / 256 ^ j % 256

def sBytes (w : Nat) (v : Int) : List Nat := leBytes w (v % 2 ^ (8 * w)).toNat

def arr (w : Nat) (f : Nat → Int) (len : Nat) : List Nat := (List.range len).flatMap fun i => sBytes w (f i)

def words (f : Nat → BitVec 64) (len : Nat) : List Nat :=
  (List.range len).flatMap fun k => leBytes 8 (f k).toNat

/-- The model's inputs from the scalar fields and the region bytes. -/
def decode (vm1sz vm2sz elen longcode level n m nactive init : Int) : List (List Nat) → Option (Par × St)
  | [lab, ptn, active, v, d, e, cst, act, hits, hcl, vm1, vm2, tail] =>
    if 0 ≤ vm1sz ∧ 0 ≤ vm2sz ∧ 0 ≤ elen ∧ 0 ≤ longcode ∧ 0 ≤ n ∧ 0 ≤ m ∧ 0 ≤ nactive ∧
        tail.drop 332 = List.replicate 512 0 then
      some ({ n := n.toNat, m := m.toNat, level, init := init ≠ 0, vm1sz := vm1sz.toNat,
              vm2sz := vm2sz.toNat, elen := elen.toNat, v := uAt 8 v, d := sAt 4 d, e := sAt 4 e },
            { lab := sAt 4 lab, ptn := sAt 4 ptn, active := wordAt active, cst := sAt 4 cst,
              act := sAt 4 act, hits := sAt 4 hits, hcl := sAt 4 hcl, vm1 := sAt 2 vm1,
              vm2 := sAt 2 vm2, stk := fun i => sAt 4 tail (i + 3), numcells := sAt 4 tail 0,
              mv1 := sAt 4 tail 1, mv2 := sAt 4 tail 2, nactive := nactive.toNat,
              longcode := longcode.toNat })
    else none
  | _ => none

/-- The new contents of every region (the read-only ones and the struct's `bm` unchanged). -/
def encode (P : Par) (s : St) (ins : List (List Nat)) : List (List Nat) :=
  [arr 4 s.lab P.n, arr 4 s.ptn P.n, words s.active P.m, ins.getD 3 [], ins.getD 4 [], ins.getD 5 [],
   arr 4 s.cst P.n, arr 4 s.act P.n, arr 4 s.hits P.n, arr 4 s.hcl P.n, arr 2 s.vm1 P.vm1sz,
   arr 2 s.vm2 P.vm2sz,
   sBytes 4 s.numcells ++ sBytes 4 s.mv1 ++ sBytes 4 s.mv2 ++ arr 4 s.stk 80 ++ (ins.getD 12 []).drop 332]

/-- `refine_sg_pure` on bytes: the returned `longcode` and the new region contents. -/
def onBytes (vm1sz vm2sz elen longcode level n m nactive init : Int) (ins : List (List Nat)) :
    Option (Nat × List (List Nat)) :=
  match decode vm1sz vm2sz elen longcode level n m nactive init ins with
  | some (P, s) => (run P s).map fun s' => (s'.longcode, encode P s' ins)
  | none => none

end NautyVerified.Sparse.RefineSg
