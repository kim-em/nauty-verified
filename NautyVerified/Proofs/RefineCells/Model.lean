/-!
# The model of `refine_cells`

`refine_cells` (`c/opt/naugraph.c`) is refine's loop over the cells for a
nontrivial splitting cell, in clist's form: it walks the list of cells kept in `count` and
keeps the list up to date. On track 2 it is replaced by `asm/refine_cells.S`
(`experiments/hybrid`). This file is the meeting point of three proofs: the C
function against the model (Clight), the assembly against the model (Kraken),
and the model against HexGraphIso's `refineNontrivial` cell pass (pure).

The model mirrors the C loop by loop (and the assembly, which skips the relinking scan of a
cell that does not split, as the C does) on decoded contents: `int` arrays as
`Nat → Int`, `set` arrays as `Nat → BitVec 64`, indexed by element. It returns
`none` outside its domain (`Dom`, and a count above `n + 1` in a cell that
splits, and a cell end `posp[c]` outside `[c, n)`), where the C function's behaviour is
not defined or not claimed.

Each listed cell's end is read from `posp = bucket + (n + 2)` (`St.posp`), which the
routine keeps up to date (`posp[c1] = c2-1` for each fragment in the group scan) and reads
again in the relinking scan; `ptn` is only written. The domain's `last` is no longer used
by the routine (only by the plain walk `cellsPlain`, which scans `ptn`).
-/

namespace NautyVerified.RefineCells

/-- The inputs `refine_cells` only reads. `g k` and `ws k` are the `k`th words of
the graph and of `workset`. -/
structure Par where
  n : Nat
  m : Nat
  wlo : Nat
  wn : Nat
  level : Int
  g : Nat → BitVec 64
  ws : Nat → BitVec 64

/-- The contents `refine_cells` reads and writes. -/
structure St where
  lab : Nat → Int
  ptn : Nat → Int
  count : Nat → Int
  bucket : Nat → Int
  workperm : Nat → Int
  active : Nat → BitVec 64
  numcells : Int
  hint : Int
  maxpos : Int
  longcode : Nat
  /-- Each listed cell's end, kept in `posp = bucket + (n + 2)`. -/
  posp : Nat → Int

/-- Pointwise update. -/
@[inline] def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

/-- nauty's `MASH`, as HexGraphIso's `mash`: `0o65435 = 27421`, `0o77777 = 32767`. -/
@[inline] def mash (l i : Nat) : Nat := ((l ^^^ 27421) + i) &&& 32767

/-- `NV_BIT(c)` within its word `c / 64`. -/
@[inline] def bit (c : Nat) : BitVec 64 := (1#64 <<< 63) >>> (c % 64)

@[inline] def addElt (a : Nat → BitVec 64) (c : Nat) : Nat → BitVec 64 :=
  upd a (c / 64) (a (c / 64) ||| bit c)

@[inline] def delElt (a : Nat → BitVec 64) (c : Nat) : Nat → BitVec 64 :=
  upd a (c / 64) (a (c / 64) &&& ~~~bit c)

@[inline] def isElt (a : Nat → BitVec 64) (c : Nat) : Bool := a (c / 64) &&& bit c != 0

/-- The domain of the model, on the entry contents. -/
structure Dom (P : Par) (s : St) : Prop where
  n_pos : 0 < P.n
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  wn_pos : 0 < P.wn
  window : P.wlo + P.wn ≤ P.m
  last : s.ptn (P.n - 1) ≤ P.level
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  numcells : 0 ≤ s.numcells ∧ s.numcells + P.n < 2 ^ 31
  longcode : s.longcode < 32768
  /-- The graph's rows are symmetric below `n` (undirected): the assembly may count a member
  `u` into a splitter `v` from bit `u` of row `v` instead of bit `v` of row `u`. -/
  symm : ∀ u < P.n, ∀ v < P.n,
    isElt (fun k => P.g (u * P.m + k)) v = isElt (fun k => P.g (v * P.m + k)) u

instance (P : Par) (s : St) : Decidable (Dom P s) :=
  if h : 0 < P.n ∧ P.n ≤ 64 * P.m ∧ 64 * P.m < 2 ^ 31 ∧ 0 < P.wn ∧ P.wlo + P.wn ≤ P.m ∧
      s.ptn (P.n - 1) ≤ P.level ∧ (∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n) ∧
      (0 ≤ s.numcells ∧ s.numcells + P.n < 2 ^ 31) ∧ s.longcode < 32768 ∧
      (∀ u < P.n, ∀ v < P.n,
        isElt (fun k => P.g (u * P.m + k)) v = isElt (fun k => P.g (v * P.m + k)) u) then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_le, d.m_lt, d.wn_pos, d.window, d.last, d.lab, d.numcells,
      d.longcode, d.symm⟩

/-- `for (cell2 = j; ptn[cell2] > level; ++cell2) {}`, with at most `k` steps. -/
def cellEnd (ptn : Nat → Int) (level : Int) : Nat → Nat → Nat
  | 0, j => j
  | k + 1, j => if ptn j > level then cellEnd ptn level k (j + 1) else j

/-- `|row(v) ∩ workset|` over the window: `wn` words from `wlo`. -/
def rowCount (P : Par) (v : Nat) : Nat :=
  ((List.range P.wn).map fun k => (P.ws (P.wlo + k) &&& P.g (v * P.m + P.wlo + k)).cpop.toNat).sum

/-- The member loop from `i`, `k` members left: writes `count[i]` and keeps the
running minimum and maximum. -/
def members (P : Par) (lab : Nat → Int) :
    Nat → Nat → (Nat → Int) → Nat → Nat → (Nat → Int) × Nat × Nat
  | 0, _, count, bmin, bmax => (count, bmin, bmax)
  | k + 1, i, count, bmin, bmax =>
    let c := rowCount P (lab i).toNat
    members P lab k (i + 1) (upd count i c) (min bmin c) (max bmax c)

/-- `for (i = lo; i < lo + k; ++i) bucket[i] = 0;` -/
def zero (bucket : Nat → Int) : Nat → Nat → Nat → Int
  | 0, _ => bucket
  | k + 1, i => zero (upd bucket i 0) k (i + 1)

/-- `for (i = lo; i < lo + k; ++i) ++bucket[count[i]];` -/
def fill (count : Nat → Int) (bucket : Nat → Int) : Nat → Nat → Nat → Int
  | 0, _ => bucket
  | k + 1, i =>
    let b := (count i).toNat
    fill count (upd bucket b (bucket b + 1)) k (i + 1)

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
  posp : Nat → Int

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
  { s with posp := upd s.posp c1.toNat (c2 - 1), c1 := c2 }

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

/-- One nontrivial cell `[cell1, cell2]`, `cell1 < cell2`. `none` if a count exceeds
`n + 1` in a cell that splits (the bucket holds `n + 2` entries). -/
def cell (P : Par) (cell1 cell2 : Nat) (s : St) : Option St :=
  let len := cell2 + 1 - cell1
  let (count, bmin, bmax) := members P s.lab len cell1 s.count (P.n + 1) 0
  let s := { s with count := count }
  if bmin = bmax then some { s with longcode := mash s.longcode (bmin + cell1) } else
  if bmax > P.n + 1 then none else
  let bucket := zero s.bucket (bmax + 1 - bmin) bmin
  let bucket := fill count bucket len cell1
  let r := scan P.level cell1 cell2 (bmax + 1 - bmin) bmin
    { c1 := cell1, maxcell := -1, bucket, ptn := s.ptn, active := s.active,
      numcells := s.numcells, hint := s.hint, maxpos := s.maxpos, longcode := s.longcode,
      posp := s.posp }
  let (bucket, workperm) := place count s.lab len cell1 r.bucket s.workperm
  let lab := copy workperm len cell1 s.lab
  let active := if isElt r.active cell1 then r.active
    else delElt (addElt r.active cell1) r.maxpos.toNat
  some (St.mk lab r.ptn count bucket workperm active r.numcells r.hint r.maxpos r.longcode r.posp)

/-- `for (cell1 = j; cell1 < n; cell1 = cell2 + 1)`, with at most `k` cells left: the plain
walk over every cell (`refine_cells` before clist), which the list walk `cells` computes on
everything but `count` when the list is valid. -/
def cellsPlain (P : Par) : Nat → Nat → St → Option St
  | 0, _, s => some s
  | k + 1, cell1, s =>
    if cell1 < P.n then
      let cell2 := cellEnd s.ptn P.level (P.n - cell1) cell1
      if cell1 = cell2 then cellsPlain P k (cell1 + 1) s else
      match cell P cell1 cell2 s with
      | some s => cellsPlain P k (cell2 + 1) s
      | none => none
    else some s

/-- Whether the cell `[cell1, cell2]` splits: its counts are not all equal (the test
`bmin == bmax` after the member loop). -/
def splits (P : Par) (cell1 cell2 : Nat) (s : St) : Bool :=
  let r := members P s.lab (cell2 + 1 - cell1) cell1 s.count (P.n + 1) 0
  r.2.1 != r.2.2

/-- After a cell `[cell1, cell2]` splits, its fragments other than the first are linked
in after `prev`, with at most `k` fragments left:
`for (c1 = j; c1 <= cell2; c1 = c2 + 1) { c2 = posp[c1];
if (c1 != c2 && c1 != cell1) { count[c1] = next; count[prev] = c1; prev = c1; } }`.
Returns `count` and `prev`; `none` if a fragment's end `posp[c1]` is not in `[c1, n)`. -/
def relink (P : Par) (posp : Nat → Int) (cell1 cell2 : Nat) (next : Int) :
    Nat → Nat → Nat → (Nat → Int) → Option ((Nat → Int) × Nat)
  | 0, _, prev, count => some (count, prev)
  | k + 1, c1, prev, count =>
    if c1 ≤ cell2 then
      let e := posp c1
      if ¬ ((c1 : Int) ≤ e ∧ e < P.n) then none else
      let c2 := e.toNat
      if c1 ≠ c2 ∧ c1 ≠ cell1 then
        relink P posp cell1 cell2 next k (c2 + 1) c1 (upd (upd count c1 next) prev c1)
      else relink P posp cell1 cell2 next k (c2 + 1) prev count
    else some (count, prev)

/-- The list walk `for (cell1 = j; cell1 < n; cell1 = next)` from `cell1` with the last kept
listed start `prev`, at most `k` listed cells left. `count[c]` links the listed cell starts
(`Refine/CellList.lean`). A listed singleton other than `0` is unlinked; a nonsingleton
cell is processed by `cell`, keeps its link and, if it split, has its other nonsingleton
fragments linked in after it. `none` if a link does not move forward, or the walk does not
end within `k` cells. -/
def cells (P : Par) : Nat → Nat → Nat → St → Option St
  | 0, cell1, _, s => if cell1 < P.n then none else some s
  | k + 1, cell1, prev, s =>
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      let e := s.posp cell1
      if ¬ ((cell1 : Int) ≤ e ∧ e < P.n) then none else
      let cell2 := e.toNat
      if cell1 = cell2 then
        cells P k next.toNat prev (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match cell P cell1 cell2 s with
      | none => none
      | some s' =>
        let s' := { s' with count := upd s'.count cell1 next }
        if splits P cell1 cell2 s then
          match relink P s'.posp cell1 cell2 next (cell2 + 1 - cell1) cell1 cell1 s'.count with
          | none => none
          | some r => cells P k next.toNat r.2 { s' with count := r.1 }
        else cells P k next.toNat cell1 s'
    else some s

/-- `refine_cells` on its domain. -/
def run (P : Par) (s : St) : Option St :=
  if Dom P s then cells P (P.n + 1) 0 0 s else none

/-! ## Bytes

The routine's regions, as byte lists (each byte a `Nat` below 256), in the order
the external semantics lists them: the graph (`8mn` bytes, read), `lab`, `ptn`
(`4n`), `*numcells` (4), `count` (`4n`), `active` (`8m`), `workset` (`8m`,
read), `bucket` (`4(n+2)`), `workperm` (`4n`), the struct's `hint` and
`maxpos` (8) and `posp` (`4n`, at `bucket + (n + 2)`, so in `bucket`'s block after the
`4(n+2)` bytes of `bucket`). The other inputs are the `int` fields `level`, `m`, `n`, `wlo`,
`wn` and the `long` field `longcode`. -/

/-- Little-endian value of a byte list. -/
def le : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * le bs

/-- The signed `int` at element `i`. -/
def intAt (bs : List Nat) (i : Nat) : Int :=
  let u := le ((bs.drop (4 * i)).take 4)
  if u < 2 ^ 31 then u else (u : Int) - 2 ^ 32

/-- The 64-bit word at element `k`. -/
def wordAt (bs : List Nat) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (le ((bs.drop (8 * k)).take 8))

/-- The `w` little-endian bytes of `v`. -/
def leBytes (w v : Nat) : List Nat := (List.range w).map fun j => v / 256 ^ j % 256

def intBytes (v : Int) : List Nat := leBytes 4 (v % 2 ^ 32).toNat

def ints (f : Nat → Int) (len : Nat) : List Nat := (List.range len).flatMap fun i => intBytes (f i)

def words (f : Nat → BitVec 64) (len : Nat) : List Nat :=
  (List.range len).flatMap fun k => leBytes 8 (f k).toNat

/-- The model's inputs from the scalar fields and the region bytes. -/
def decode (level m n wlo wn longcode : Int) : List (List Nat) → Option (Par × St)
  | [g, lab, ptn, nc, count, active, ws, bucket, wp, hm, posp] =>
    if 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ wlo ∧ 0 ≤ wn ∧ 0 ≤ longcode then
      some ({ n := n.toNat, m := m.toNat, wlo := wlo.toNat, wn := wn.toNat, level,
              g := wordAt g, ws := wordAt ws },
            { lab := intAt lab, ptn := intAt ptn, count := intAt count, bucket := intAt bucket,
              workperm := intAt wp, active := wordAt active, numcells := intAt nc 0,
              hint := intAt hm 0, maxpos := intAt hm 1, longcode := longcode.toNat,
              posp := intAt posp })
    else none
  | _ => none

/-- The new contents of every region (the read-only ones unchanged). -/
def encode (P : Par) (s : St) (ins : List (List Nat)) : List (List Nat) :=
  [ins.getD 0 [], ints s.lab P.n, ints s.ptn P.n, intBytes s.numcells, ints s.count P.n,
   words s.active P.m, ins.getD 6 [], ints s.bucket (P.n + 2), ints s.workperm P.n,
   intBytes s.hint ++ intBytes s.maxpos, ints s.posp P.n]

/-- `refine_cells` on bytes: the returned `longcode` and the new region contents. -/
def onBytes (level m n wlo wn longcode : Int) (ins : List (List Nat)) :
    Option (Nat × List (List Nat)) :=
  match decode level m n wlo wn longcode ins with
  | some (P, s) => (run P s).map fun s' => (s'.longcode, encode P s' ins)
  | none => none

end NautyVerified.RefineCells
