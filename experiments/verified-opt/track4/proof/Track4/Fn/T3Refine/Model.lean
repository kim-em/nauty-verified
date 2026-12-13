/-!
# The model of `t3_refine`

Track 3's `t3_refine` (`track3/asm/t3.s`) is nauty's dense `refine` for general `m` in track 1's
form (`opt-track1/c/opt/naugraph.c`, `refine` and `refine_trivial`): the cell starts are kept as a
singly linked list in `count` (`count[c]` is the next listed start after `c`, `n` at the end;
singleton cells other than `0` are pruned while the passes walk), a two-member splitter
(`split2 = split1 + 1`) counts each vertex by two bit tests, and otherwise the count is the
popcount of `workset ∧ row` over the window of `workset`'s nonzero words.

This model mirrors the C loop by loop, on decoded memory contents: `int` arrays as `Nat → Int`,
`set` arrays as `Nat → BitVec 64` (word `k`; nauty's bit order, element `64 k + j` is the bit
`63 - j`). It is the meeting point of the Kraken proof of the assembly (block and loop lemmas
against these definitions) and the pure proof that it computes HexGraphIso's
`Hex.GraphIso.Nauty.refine` (`Pure*.lean`).

The assembly's entry guard (a `DYNALLOC1` block too small: jump to track 4's proved `refine`)
is not modelled; this model is the path with the blocks large enough. Alignment with A1's
`t3.s` (`track3/lead/handoffs/A1-asm.md`): the loops below are A1's loop heads; the C's peeled
first member is the `i = cell1` branch of `members`; the per-member pair test is the field
`Spl.pair`, fixed per pass; the cell tail (`count[cell1] = next; prev = cell1; relink`) runs
after every nonsingleton cell, split or not, as in the C and A1's `.Ln_tail`. The bucket
zeroing loops `.Ln_bmin`/`.Ln_bmax` are given in closed form (`members.zeroDown`/`zeroUp`).

Every loop is fuelled; a loop returns `none` when it runs out of fuel or when a guard the
assembly needs fails (a list link that does not move forward, a count that would index
`bucket` beyond its `n + 2` entries). The pure proof shows `none` never happens on the
contract's domain.

Loops (C names):
* `cellEnd`      `for (cell2 = j; ptn[cell2] > level; ++cell2) {}`
* `build`        the initial list (`count[0] = n; for (cell1 = 0; ...)`)
* `pick`         the splitter choice (`hint`, else `nextelement` after it, else from `-1`)
* `split`        the trivial pass's two-pointer swap loop of one cell
* `trivCells`    `refine_trivial`'s list walk
* `wsFill`, `wsLo`, `wsHi`  `EMPTYSET`/`ADDELEMENT` of `workset`, the window bounds
* `members`      the member loop of one cell, with the incremental bucket window
* `scan`         the group scan `for (i = bmin; i <= bmax; ++i) if (bucket[i]) ...`
* `place`, `copy` the stable placement and the copy back to `lab`
* `relink`       the fragment walk linking new nonsingleton fragments after a split
* `ntCells`      the nontrivial pass's list walk
* `loop`         the main `while (*numcells < n && pick)` loop
-/

namespace Track3.Refine

/-- The inputs `refine` only reads: `n`, `m`, `level`, and the graph words (row `v` is the
words `g (m * v) .. g (m * v + m - 1)`). -/
structure Par where
  n : Nat
  m : Nat
  level : Int
  g : Nat → BitVec 64

/-- The contents `refine` reads and writes. `ws` is `workset` (`m` words), `count` holds the cell
list, `bucket` (`n + 2` entries) and `workperm` (`n`) are scratch. `hint`, `maxpos` and
`longcode` are locals. -/
structure St where
  lab : Nat → Int
  ptn : Nat → Int
  count : Nat → Int
  bucket : Nat → Int
  workperm : Nat → Int
  active : Nat → BitVec 64
  ws : Nat → BitVec 64
  numcells : Int
  hint : Int
  maxpos : Int
  longcode : Nat

/-- Pointwise update. -/
@[inline] def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

/-- nauty's `MASH` (HexGraphIso's `mash`): `0o65435 = 27421`, `0o77777 = 32767`. -/
@[inline] def mash (l i : Nat) : Nat := ((l ^^^ 27421) + i) &&& 32767

/-- nauty's `CLEANUP`. -/
@[inline] def cleanup (l : Nat) : Nat := l % 32767

/-- `bit[c % 64]`. -/
@[inline] def bit (c : Nat) : BitVec 64 := (1#64 <<< 63) >>> (c % 64)

@[inline] def addElt (a : Nat → BitVec 64) (c : Nat) : Nat → BitVec 64 :=
  upd a (c / 64) (a (c / 64) ||| bit c)

@[inline] def delElt (a : Nat → BitVec 64) (c : Nat) : Nat → BitVec 64 :=
  upd a (c / 64) (a (c / 64) &&& ~~~bit c)

@[inline] def isElt (a : Nat → BitVec 64) (c : Nat) : Bool := a (c / 64) &&& bit c != 0

/-- `ISELEMENT(GRAPHROW(g, v, m), c)`. -/
@[inline] def adj (P : Par) (v c : Nat) : Bool := P.g (P.m * v + c / 64) &&& bit c != 0

/-! ## Cell ends and the initial list -/

/-- `for (cell2 = j; ptn[cell2] > level; ++cell2) {}`, at most `k` steps. -/
def cellEnd (ptn : Nat → Int) (level : Int) : Nat → Nat → Nat
  | 0, j => j
  | k + 1, j => if ptn j > level then cellEnd ptn level k (j + 1) else j

/-- The initial list, from `cell1` with last listed start `prev`, at most `k` cells:
`for (; cell1 < n; cell1 = cell2 + 1) { cell2 = end; if (cell1 != cell2 && cell1 != 0)
{ count[cell1] = n; count[prev] = cell1; prev = cell1; } }`. Run with `count[0] = n` set. -/
def build (P : Par) (ptn : Nat → Int) : Nat → Nat → Nat → (Nat → Int) → Nat → Int
  | 0, _, _, count => count
  | k + 1, cell1, prev, count =>
    if cell1 < P.n then
      let cell2 := cellEnd ptn P.level (P.n - cell1) cell1
      if cell1 ≠ cell2 ∧ cell1 ≠ 0 then
        build P ptn k (cell2 + 1) cell1 (upd (upd count cell1 P.n) prev cell1)
      else build P ptn k (cell2 + 1) prev count
    else count

/-! ## The splitter choice -/

/-- The least element `≥ j` of the `m`-word set `a`, at most `k` positions tried
(`nextelement(a, m, j - 1)`). -/
def nextFrom (a : Nat → BitVec 64) (m : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, j => if j < 64 * m then (if isElt a j then some j else nextFrom a m k (j + 1)) else none

/-- `split1 = hint` if active, else `nextelement(active, M, hint)`, else
`nextelement(active, M, -1)`. -/
def pick (m : Nat) (active : Nat → BitVec 64) (hint : Nat) : Option Nat :=
  if isElt active hint then some hint
  else match nextFrom active m (64 * m) (hint + 1) with
    | some v => some v
    | none => nextFrom active m (64 * m) 0

/-! ## The trivial pass -/

/-- The swap loop of one cell by adjacency to `v` (`gptr = GRAPHROW(g, v, m)`), at most `k`
steps: `while (c1 <= c2) { labc1 = lab[c1]; if (ISELEMENT(gptr, labc1)) ++c1; else
{ lab[c1] = lab[c2]; lab[c2] = labc1; --c2; } }`. Returns `(lab, c1, c2)`. -/
def split (P : Par) (v : Nat) : Nat → (Nat → Int) → Int → Int → Option ((Nat → Int) × Int × Int)
  | 0, lab, c1, c2 => if c1 ≤ c2 then none else some (lab, c1, c2)
  | k + 1, lab, c1, c2 =>
    if c1 ≤ c2 then
      let labc1 := lab c1.toNat
      if adj P v labc1.toNat then split P v k lab (c1 + 1) c2
      else split P v k (upd (upd lab c1.toNat (lab c2.toNat)) c2.toNat labc1) c1 (c2 - 1)
    else some (lab, c1, c2)

/-- The bookkeeping after the swap loop of the cell `[cell1, cell2]` left `c1`, `c2`
(`if (c2 >= cell1 && c1 <= cell2) { ptn[c2] = level; ... }`), and the list update
(`prev = cell1; if (...) { count[c1] = next; count[cell1] = c1; prev = c1; }`).
Returns the state and the new `prev`. -/
def trivSplit (P : Par) (cell1 cell2 : Nat) (next : Int) (c1 c2 : Int) (s : St) : St × Nat :=
  if c2 ≥ cell1 ∧ c1 ≤ cell2 then
    let s := { s with ptn := upd s.ptn c2.toNat P.level, longcode := mash s.longcode c2.toNat,
                      numcells := s.numcells + 1 }
    let s := if isElt s.active cell1 ∨ c2 - cell1 ≥ cell2 - c1 then
        { s with active := addElt s.active c1.toNat,
                 hint := if c1 = cell2 then c1 else s.hint }
      else
        { s with active := addElt s.active cell1,
                 hint := if c2 = cell1 then cell1 else s.hint }
    ({ s with count := upd (upd s.count c1.toNat next) cell1 c1 }, c1.toNat)
  else (s, cell1)

/-- `refine_trivial`'s list walk for the splitter vertex `v`, from `cell1` with last kept listed
start `prev`, at most `k` listed cells. -/
def trivCells (P : Par) (v : Nat) : Nat → Nat → Nat → St → Option St
  | 0, cell1, _, s => if cell1 < P.n then none else some s
  | k + 1, cell1, prev, s =>
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      let cell2 := cellEnd s.ptn P.level (P.n - cell1) cell1
      if cell1 = cell2 then
        trivCells P v k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match split P v (cell2 + 1 - cell1) s.lab cell1 cell2 with
      | none => none
      | some (lab, c1, c2) =>
        let r := trivSplit P cell1 cell2 next c1 c2 { s with lab := lab }
        trivCells P v k next.toNat r.2 r.1
    else some s

/-! ## The nontrivial pass -/

/-- `EMPTYSET(workset, m)` as A1's `.Lnt_clear`, top word first:
`k = m; while (k != 0) { --k; workset[k] = 0; }`, `k` words left. -/
def wsClear : Nat → (Nat → BitVec 64) → Nat → BitVec 64
  | 0, ws => ws
  | k + 1, ws => wsClear k (upd ws k 0)

/-- `for (i = split1; i <= split2; ++i) ADDELEMENT(workset, lab[i]);`, from `i`, `k` left. -/
def wsFill (lab : Nat → Int) : Nat → Nat → (Nat → BitVec 64) → Nat → BitVec 64
  | 0, _, ws => ws
  | k + 1, i, ws => wsFill lab k (i + 1) (addElt ws (lab i).toNat)

/-- `for (wlo = 0; workset[wlo] == 0; ++wlo) {}`, from `j`, at most `k` steps. -/
def wsLo (ws : Nat → BitVec 64) : Nat → Nat → Nat
  | 0, j => j
  | k + 1, j => if ws j = 0 then wsLo ws k (j + 1) else j

/-- `for (wn = m; workset[wn-1] == 0; --wn) {}`, from `j`, at most `k` steps. -/
def wsHi (ws : Nat → BitVec 64) : Nat → Nat → Nat
  | 0, j => j
  | k + 1, j => if ws (j - 1) = 0 then wsHi ws k (j - 1) else j

/-- The splitter of a nontrivial pass: the window `[wlo, wlo + wn)` of `workset`, and the two
vertices `v1 = lab[split1]`, `v2 = lab[split2]` with `pair` when `split2 = split1 + 1`. -/
structure Spl where
  wlo : Nat
  wn : Nat
  pair : Bool
  v1 : Nat
  v2 : Nat

/-- `sum over c1 < wn of POPCOUNT(workset[wlo + c1] & row[wlo + c1])` for row `v`. -/
def winCount (P : Par) (ws : Nat → BitVec 64) (wlo wn v : Nat) : Nat :=
  ((List.range wn).map fun k => (ws (wlo + k) &&& P.g (P.m * v + wlo + k)).cpop.toNat).sum

/-- The count of vertex `v` into the splitter: two bit tests for a two-member splitter
(`clpair`), the window popcount otherwise. -/
def vcount (P : Par) (ws : Nat → BitVec 64) (sp : Spl) (v : Nat) : Nat :=
  if sp.pair then
    (if adj P v sp.v1 then 1 else 0) + (if sp.v2 ≠ sp.v1 ∧ adj P v sp.v2 then 1 else 0)
  else winCount P ws sp.wlo sp.wn v

/-- The member loop of the cell starting at `cell1`, from `i`, `k` members left (A1's single
loop `.Ln_elem` with the branch on `i == cell1` for the C's peeled first member):
`cnt = ...; if (i == cell1) { count[i] = bmin = bmax = cnt; bucket[cnt] = 1; } else
{ while (bmin > cnt) bucket[--bmin] = 0; while (bmax < cnt) bucket[++bmax] = 0;
++bucket[cnt]; count[i] = cnt; }`. `none` if a count exceeds `n + 1`. Returns
`(count, bucket, bmin, bmax)`. -/
def members (P : Par) (ws : Nat → BitVec 64) (sp : Spl) (lab : Nat → Int) (cell1 : Nat) :
    Nat → Nat → (Nat → Int) → (Nat → Int) → Nat → Nat →
      Option ((Nat → Int) × (Nat → Int) × Nat × Nat)
  | 0, _, count, bucket, bmin, bmax => some (count, bucket, bmin, bmax)
  | k + 1, i, count, bucket, bmin, bmax =>
    let c := vcount P ws sp (lab i).toNat
    if c > P.n + 1 then none else
    if i = cell1 then
      members P ws sp lab cell1 k (i + 1) (upd count i c) (upd bucket c 1) c c
    else
    let bucket := zeroDown bucket bmin c
    let bucket := zeroUp bucket bmax c
    let bucket := upd bucket c (bucket c + 1)
    members P ws sp lab cell1 k (i + 1) (upd count i c) bucket (min bmin c) (max bmax c)
where
  /-- `while (bmin > cnt) bucket[--bmin] = 0;` -/
  zeroDown (bucket : Nat → Int) (bmin c : Nat) : Nat → Int :=
    fun j => if c ≤ j ∧ j < bmin then 0 else bucket j
  /-- `while (bmax < cnt) bucket[++bmax] = 0;` -/
  zeroUp (bucket : Nat → Int) (bmax c : Nat) : Nat → Int :=
    fun j => if bmax < j ∧ j ≤ c then 0 else bucket j

/-- The state of the group scan: `c1`, `maxcell` and the written contents. -/
structure Scan where
  c1 : Int
  maxcell : Int
  bucket : Nat → Int
  ptn : Nat → Int
  active : Nat → BitVec 64
  numcells : Int
  hint : Int
  maxpos : Int
  longcode : Nat

/-- One step of the group scan at bucket index `i`. -/
def scanStep (level : Int) (cell1 cell2 : Nat) (i : Nat) (s : Scan) : Scan :=
  let b := s.bucket i
  if b = 0 then s else
  let c1 := s.c1
  let c2 := c1 + b
  let s := { s with bucket := upd s.bucket i c1, longcode := mash s.longcode (i + c1.toNat) }
  let s := if c2 - c1 > s.maxcell then { s with maxcell := c2 - c1, maxpos := c1 } else s
  let s := if c1 ≠ (cell1 : Int) then
      { s with active := addElt s.active c1.toNat,
               hint := if c2 - c1 = 1 then c1 else s.hint,
               numcells := s.numcells + 1 }
    else s
  let s := if c2 ≤ (cell2 : Int) then { s with ptn := upd s.ptn (c2 - 1).toNat level } else s
  { s with c1 := c2 }

/-- `for (i = lo; i < lo + k; ++i) if (bucket[i]) { ... }` -/
def scan (level : Int) (cell1 cell2 : Nat) : Nat → Nat → Scan → Scan
  | 0, _, s => s
  | k + 1, i, s => scan level cell1 cell2 k (i + 1) (scanStep level cell1 cell2 i s)

/-- `for (i = lo; i < lo + k; ++i) workperm[bucket[count[i]]++] = lab[i];` -/
def place (count lab : Nat → Int) : Nat → Nat → (Nat → Int) → (Nat → Int) → (Nat → Int) × (Nat → Int)
  | 0, _, bucket, workperm => (bucket, workperm)
  | k + 1, i, bucket, workperm =>
    let b := (count i).toNat
    let p := bucket b
    place count lab k (i + 1) (upd bucket b (p + 1)) (upd workperm p.toNat (lab i))

/-- `for (i = lo; i < lo + k; ++i) lab[i] = workperm[i];` -/
def copy (workperm : Nat → Int) : Nat → Nat → (Nat → Int) → Nat → Int
  | 0, _, lab => lab
  | k + 1, i, lab => copy workperm k (i + 1) (upd lab i (workperm i))

/-- One nonsingleton cell `[cell1, cell2]` of the nontrivial pass, up to (not including) the
list update: the members, then, if the counts differ, the scan, placement, copy and active fix.
Returns the state and whether the cell split. -/
def ntCell (P : Par) (sp : Spl) (cell1 cell2 : Nat) (s : St) : Option (St × Bool) :=
  match members P s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 with
  | none => none
  | some (count, bucket, bmin, bmax) =>
    if bmin = bmax then
      some ({ s with count, bucket, longcode := mash s.longcode (bmin + cell1) }, false)
    else
    let r := scan P.level cell1 cell2 (bmax + 1 - bmin) bmin
      { c1 := cell1, maxcell := -1, bucket, ptn := s.ptn, active := s.active,
        numcells := s.numcells, hint := s.hint, maxpos := s.maxpos, longcode := s.longcode }
    let len := cell2 + 1 - cell1
    let (bucket, workperm) := place count s.lab len cell1 r.bucket s.workperm
    let lab := copy workperm len cell1 s.lab
    let active := if isElt r.active cell1 then r.active
      else delElt (addElt r.active cell1) r.maxpos.toNat
    some ({ s with lab, ptn := r.ptn, count, bucket, workperm, active, numcells := r.numcells,
                   hint := r.hint, maxpos := r.maxpos, longcode := r.longcode }, true)

/-- After the cell `[cell1, cell2]`: `for (c1 = j; c1 <= cell2; c1 = c2 + 1) { c2 = end;
if (c1 != c2 && c1 != cell1) { count[c1] = next; count[prev] = c1; prev = c1; } }`, at most
`k` fragments. Returns `count` and `prev`. -/
def relink (P : Par) (ptn : Nat → Int) (cell1 cell2 : Nat) (next : Int) :
    Nat → Nat → Nat → (Nat → Int) → (Nat → Int) × Nat
  | 0, _, prev, count => (count, prev)
  | k + 1, c1, prev, count =>
    if c1 ≤ cell2 then
      let c2 := cellEnd ptn P.level (P.n - c1) c1
      if c1 ≠ c2 ∧ c1 ≠ cell1 then
        relink P ptn cell1 cell2 next k (c2 + 1) c1 (upd (upd count c1 next) prev c1)
      else relink P ptn cell1 cell2 next k (c2 + 1) prev count
    else (count, prev)

/-- The nontrivial pass's list walk from `cell1` with last kept listed start `prev`, at most
`k` listed cells. After a nonsingleton cell (split or not, as in the C) `count[cell1] = next;
prev = cell1;` and the fragment walk `relink` run. -/
def ntCells (P : Par) (sp : Spl) : Nat → Nat → Nat → St → Option St
  | 0, cell1, _, s => if cell1 < P.n then none else some s
  | k + 1, cell1, prev, s =>
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      let cell2 := cellEnd s.ptn P.level (P.n - cell1) cell1
      if cell1 = cell2 then
        ntCells P sp k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match ntCell P sp cell1 cell2 s with
      | none => none
      | some (s', _) =>
        let r := relink P s'.ptn cell1 cell2 next (cell2 + 1 - cell1) cell1 cell1
          (upd s'.count cell1 next)
        ntCells P sp k next.toNat r.2 { s' with count := r.1 }
    else some s

/-! ## The main loop -/

/-- One splitting pass for the splitter `split1` (already removed from `active`, with
`longcode = MASH(longcode, split1 + split2)` done). -/
def pass (P : Par) (split1 split2 : Nat) (s : St) : Option St :=
  if split1 = split2 then
    trivCells P (s.lab split1).toNat (P.n + 1) 0 0 s
  else
    let ws := wsFill s.lab (split2 + 1 - split1) split1 (wsClear P.m s.ws)
    let wlo := wsLo ws P.m 0
    let wn := wsHi ws P.m P.m - wlo
    let sp : Spl := { wlo, wn, pair := split2 = split1 + 1,
                      v1 := (s.lab split1).toNat, v2 := (s.lab split2).toNat }
    ntCells P sp (P.n + 1) 0 0
      { s with ws, longcode := mash s.longcode (split2 - split1 + 1) }

/-- The main loop: `while (*numcells < n && pick) { DELELEMENT(active, split1); split2 = end;
longcode = MASH(longcode, split1 + split2); pass }`, at most `k` iterations. -/
def loop (P : Par) : Nat → St → Option St
  | 0, s => if s.numcells < P.n ∧ (pick P.m s.active s.hint.toNat).isSome then none else some s
  | k + 1, s =>
    if s.numcells < P.n then
      match pick P.m s.active s.hint.toNat with
      | none => some s
      | some split1 =>
        let split2 := cellEnd s.ptn P.level (P.n - split1) split1
        let s := { s with active := delElt s.active split1,
                          longcode := mash s.longcode (split1 + split2) }
        match pass P split1 split2 s with
        | none => none
        | some s => loop P k s
    else some s

/-- `refine` from the entry contents `s` (its `lab`, `ptn`, `active`, `numcells`; the other
fields are scratch): the list build, the locals' initial values, the main loop, and the final
code. Returns the final state and `*code`. -/
def run (P : Par) (s : St) : Option (St × Nat) :=
  let count := build P s.ptn P.n 0 0 (upd s.count 0 P.n)
  let s := { s with count, hint := 0, maxpos := 0, longcode := s.numcells.toNat }
  match loop P (4 * P.n + 8) s with
  | none => none
  | some s =>
    let lc := mash s.longcode s.numcells.toNat
    some ({ s with longcode := lc }, cleanup lc)

end Track3.Refine
