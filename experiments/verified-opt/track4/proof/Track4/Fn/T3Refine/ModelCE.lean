import Track4.Fn.T3Refine.Model

/-!
# The model of `t3_refine`, iteration 6 ("CT3": cellend kept in `count[c+1]`)

Iteration 6 of `t3_refine` (`track3/asm/t3.s`, `track3/lead/iter6-design.md`) keeps, besides the
cell list of `Model.lean`, the end of every nonsingleton cell in `count`: for every cell start
`c` with `ptn[c] > level`, `count[c+1] = cellEnd(c)` (EndInv). Slot `c + 1` lies inside the cell,
so it is never a list slot. The cell-end scans `.Lsplit2`, `.Lt_scan` and `.Ln_scan` are gone
(replaced by one sign-extended load `movslq 4(count, c, 4)`); the scans `.Linit_scan` and
`.Ln_subscan` stay, and write the ends.

This file defines the changed loops with the suffix `E`; every unchanged function (`cellEnd`,
`pick`, `split`, `wsClear`, `wsFill`, `wsLo`, `wsHi`, `Spl`, `vcount`, `members`, `scan`,
`place`, `copy`, `ntCell`, `mash`, `cleanup`, ...) is `Model.lean`'s. Same conventions as
`Model.lean`: every loop is fuelled with the same fuel, and returns `none` on exhaustion or when a
guard the assembly needs fails.

## The new guard (a loaded cell end)
Where the assembly reads `cell2 = count[c + 1]` (an `Int`, the `movslq` of the stored 32-bit
word), the model returns `none` unless `c < cell2 ∧ cell2 < n` (`endAt`), and then uses
`cell2.toNat`. Under EndInv the loaded value is `cellEnd c`, which satisfies both bounds on the
contract's domain (`ptn[c] > level` and `ptn[n-1] ≤ level`), so the guard never fires there; the
Kraken proof takes the index bounds of the cell (`c < cell2 < n`) from "the model returned
`some`". The `c < cell2` half also makes the trivial pass's `do { } while (c1 <= c2)`
(`.Lt_part`, entered with `c1 < c2`) the `while` of `split`.

## Writes
All writes are in the assembly's order (`count[c+1]` and `count[c]` alias in general, so the
order matters):
* `.Linit_cell`: `count[cell1+1] = cell2` when `cell1 != cell2`, before the `cell1 != 0` test.
* `.Lt_link`: `count[cell1+1] = c2` (if `c2 != cell1`), `count[c1+1] = cell2` (if `c1 != cell2`),
  then `count[c1] = next`, `count[cell1] = c1`.
* `.Ln_bmin`..`.Ln_subdone` (cell not split, `bmin = bmax`): `count[cell1] = next`,
  `count[cell1+1] = cell2`, `prev = cell1`, no relink.
* `.Ln_tail`/`.Ln_subcell` (cell split): `count[cell1] = next`, `prev = cell1`, then per
  fragment `[c1, c2]` with `c1 != c2`: `count[c1+1] = c2`, then if `c1 != cell1`:
  `count[c1] = next`, `count[prev] = c1`, `prev = c1`.

Loops (asm labels):
* `buildE`      `.Linit`
* `trivSplitE`  `.Lt_parted`..`.Lt_e2`..`.Lt_next`
* `trivCellsE`  `.Lt_cell`
* `relinkE`     `.Ln_sub`
* `ntCellsE`    `.Ln_cell`
* `passE`       `.Lsplit2_done` → T or `.Lnt`
* `loopE`       `.Lmain`
* `runE`        the whole routine (but the entry guard `.Lold`)
-/

namespace Track3.Refine

/-- The loaded cell end of `.Lsplit2_done`, `.Lt_cell` and `.Ln_cell`: `cell2 = count[c + 1]`
(`movslq`), `none` unless `c < cell2 < n`. -/
@[inline] def endAt (P : Par) (count : Nat → Int) (c : Nat) : Option Nat :=
  let e := count (c + 1)
  if (c : Int) < e ∧ e < (P.n : Int) then some e.toNat else none

/-- The initial list (`.Linit`), from `cell1` with last listed start `prev`, at most `k` cells:
`for (; cell1 < n; cell1 = cell2 + 1) { cell2 = end; if (cell1 != cell2) { count[cell1+1] =
cell2; if (cell1 != 0) { count[cell1] = n; count[prev] = cell1; prev = cell1; } } }`. Run with
`count[0] = n` set. -/
def buildE (P : Par) (ptn : Nat → Int) : Nat → Nat → Nat → (Nat → Int) → Nat → Int
  | 0, _, _, count => count
  | k + 1, cell1, prev, count =>
    if cell1 < P.n then
      let cell2 := cellEnd ptn P.level (P.n - cell1) cell1
      if cell1 ≠ cell2 then
        let count := upd count (cell1 + 1) cell2
        if cell1 ≠ 0 then
          buildE P ptn k (cell2 + 1) cell1 (upd (upd count cell1 P.n) prev cell1)
        else buildE P ptn k (cell2 + 1) prev count
      else buildE P ptn k (cell2 + 1) prev count
    else count

/-- The bookkeeping after the swap loop of the cell `[cell1, cell2]` left `c1`, `c2`
(`.Lt_parted`; as `trivSplit`), and the list update with the cell ends (`.Lt_link`):
`prev = cell1; if (c2 >= cell1 && c1 <= cell2) { ...; if (c2 != cell1) count[cell1+1] = c2;
if (c1 != cell2) count[c1+1] = cell2; count[c1] = next; count[cell1] = c1; prev = c1; }`.
Returns the state and the new `prev`. -/
def trivSplitE (P : Par) (cell1 cell2 : Nat) (next : Int) (c1 c2 : Int) (s : St) : St × Nat :=
  if c2 ≥ cell1 ∧ c1 ≤ cell2 then
    let s := { s with ptn := upd s.ptn c2.toNat P.level, longcode := mash s.longcode c2.toNat,
                      numcells := s.numcells + 1 }
    let s := if isElt s.active cell1 ∨ c2 - cell1 ≥ cell2 - c1 then
        { s with active := addElt s.active c1.toNat,
                 hint := if c1 = cell2 then c1 else s.hint }
      else
        { s with active := addElt s.active cell1,
                 hint := if c2 = cell1 then cell1 else s.hint }
    let count := if c2 ≠ cell1 then upd s.count (cell1 + 1) c2 else s.count
    let count := if c1 ≠ cell2 then upd count (c1.toNat + 1) cell2 else count
    ({ s with count := upd (upd count c1.toNat next) cell1 c1 }, c1.toNat)
  else (s, cell1)

/-- The trivial pass's list walk (`.Lt_cell`) for the splitter vertex `v`, from `cell1` with
last kept listed start `prev`, at most `k` listed cells. A cell is a singleton iff
`ptn[cell1] <= level`; otherwise its end is loaded from `count[cell1+1]` (`endAt`). -/
def trivCellsE (P : Par) (v : Nat) : Nat → Nat → Nat → St → Option St
  | 0, cell1, _, s => if cell1 < P.n then none else some s
  | k + 1, cell1, prev, s =>
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      if s.ptn cell1 ≤ P.level then
        trivCellsE P v k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match endAt P s.count cell1 with
      | none => none
      | some cell2 =>
      match split P v (cell2 + 1 - cell1) s.lab cell1 cell2 with
      | none => none
      | some (lab, c1, c2) =>
        let r := trivSplitE P cell1 cell2 next c1 c2 { s with lab := lab }
        trivCellsE P v k next.toNat r.2 r.1
    else some s

/-- After a split cell `[cell1, cell2]` (`.Ln_sub`): `for (c1 = j; c1 <= cell2; c1 = c2 + 1)
{ c2 = end; if (c1 != c2) { count[c1+1] = c2; if (c1 != cell1) { count[c1] = next;
count[prev] = c1; prev = c1; } } }`, at most `k` fragments. Returns `count` and `prev`. -/
def relinkE (P : Par) (ptn : Nat → Int) (cell1 cell2 : Nat) (next : Int) :
    Nat → Nat → Nat → (Nat → Int) → (Nat → Int) × Nat
  | 0, _, prev, count => (count, prev)
  | k + 1, c1, prev, count =>
    if c1 ≤ cell2 then
      let c2 := cellEnd ptn P.level (P.n - c1) c1
      if c1 ≠ c2 then
        let count := upd count (c1 + 1) c2
        if c1 ≠ cell1 then
          relinkE P ptn cell1 cell2 next k (c2 + 1) c1 (upd (upd count c1 next) prev c1)
        else relinkE P ptn cell1 cell2 next k (c2 + 1) prev count
      else relinkE P ptn cell1 cell2 next k (c2 + 1) prev count
    else (count, prev)

/-- The nontrivial pass's list walk (`.Ln_cell`) from `cell1` with last kept listed start
`prev`, at most `k` listed cells. Singleton iff `ptn[cell1] <= level`, else the end is loaded
(`endAt`). After a nonsingleton cell: if it did not split (`bmin = bmax`), `count[cell1] = next;
count[cell1+1] = cell2; prev = cell1;` and no relink; if it split, `count[cell1] = next;
prev = cell1;` and the fragment walk `relinkE` (`.Ln_tail`). -/
def ntCellsE (P : Par) (sp : Spl) : Nat → Nat → Nat → St → Option St
  | 0, cell1, _, s => if cell1 < P.n then none else some s
  | k + 1, cell1, prev, s =>
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      if s.ptn cell1 ≤ P.level then
        ntCellsE P sp k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match endAt P s.count cell1 with
      | none => none
      | some cell2 =>
      match ntCell P sp cell1 cell2 s with
      | none => none
      | some (s', false) =>
        ntCellsE P sp k next.toNat cell1
          { s' with count := upd (upd s'.count cell1 next) (cell1 + 1) cell2 }
      | some (s', true) =>
        let r := relinkE P s'.ptn cell1 cell2 next (cell2 + 1 - cell1) cell1 cell1
          (upd s'.count cell1 next)
        ntCellsE P sp k next.toNat r.2 { s' with count := r.1 }
    else some s

/-- One splitting pass for the splitter `split1` (already removed from `active`, with
`longcode = MASH(longcode, split1 + split2)` done): as `pass`, with the `E` walks. -/
def passE (P : Par) (split1 split2 : Nat) (s : St) : Option St :=
  if split1 = split2 then
    trivCellsE P (s.lab split1).toNat (P.n + 1) 0 0 s
  else
    let ws := wsFill s.lab (split2 + 1 - split1) split1 (wsClear P.m s.ws)
    let wlo := wsLo ws P.m 0
    let wn := wsHi ws P.m P.m - wlo
    let sp : Spl := { wlo, wn, pair := split2 = split1 + 1,
                      v1 := (s.lab split1).toNat, v2 := (s.lab split2).toNat }
    ntCellsE P sp (P.n + 1) 0 0
      { s with ws, longcode := mash s.longcode (split2 - split1 + 1) }

/-- The end of the splitter cell at `.Lsplit2_done`: `split2 = split1` if `ptn[split1] <= level`;
else, if `split1` is a cell start (`split1 = 0` or `ptn[split1-1] <= level`), the loaded
`count[split1+1]` (`none` if it fails `endAt`'s guard); else the scan `.Lsplit2` (`cellEnd`).
RefineContract does not say that `active` holds only cell starts, hence the scan. -/
@[inline] def split2E (P : Par) (s : St) (split1 : Nat) : Option Nat :=
  if s.ptn split1 > P.level then
    if split1 = 0 ∨ s.ptn (split1 - 1) ≤ P.level then endAt P s.count split1
    else some (cellEnd s.ptn P.level (P.n - split1) split1)
  else some split1

/-- The main loop (`.Lmain`): `while (*numcells < n && pick) { DELELEMENT(active, split1);
split2 = split2E; longcode = MASH(longcode, split1 + split2); passE }`, at most `k`
iterations (the `DELELEMENT` precedes the load of `split2`, as in the assembly). -/
def loopE (P : Par) : Nat → St → Option St
  | 0, s => if s.numcells < P.n ∧ (pick P.m s.active s.hint.toNat).isSome then none else some s
  | k + 1, s =>
    if s.numcells < P.n then
      match pick P.m s.active s.hint.toNat with
      | none => some s
      | some split1 =>
        let s := { s with active := delElt s.active split1 }
        match split2E P s split1 with
        | none => none
        | some split2 =>
        let s := { s with longcode := mash s.longcode (split1 + split2) }
        match passE P split1 split2 s with
        | none => none
        | some s => loopE P k s
    else some s

/-- `refine` (iteration 6) from the entry contents `s`: the list build with the cell ends, the
locals' initial values, the main loop, and the final code. Returns the final state and
`*code`. -/
def runE (P : Par) (s : St) : Option (St × Nat) :=
  let count := buildE P s.ptn P.n 0 0 (upd s.count 0 P.n)
  let s := { s with count, hint := 0, maxpos := 0, longcode := s.numcells.toNat }
  match loopE P (4 * P.n + 8) s with
  | none => none
  | some s =>
    let lc := mash s.longcode s.numcells.toNat
    some ({ s with longcode := lc }, cleanup lc)

end Track3.Refine
