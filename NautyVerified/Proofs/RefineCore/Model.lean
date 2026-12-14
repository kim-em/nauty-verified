import NautyVerified.Proofs.RefineCells.Model
import NautyVerified.Proofs.RefineTrivial.Model

/-!
# The model of `refine_core`

`refine_core` is the whole body of dense `refine` (`c/opt/naugraph.c`) after its allocations:
the init loop, the cell scan that builds the list of cells in `count` and each cell's end in
`posp = bucket + (n + 2)`, the main loop (splitter choice, `DELELEMENT`, `split2`, `MASH`,
and the trivial or nontrivial pass), and the final code. On track 2 it is replaced by one
assembly routine that calls the proved `refine_trivial` and `refine_cells` routines. This
file is the meeting point of three proofs: the C function against the model (Clight), the
assembly against the model (Kraken), and the model against HexGraphIso's `refine` (pure).

The two passes are the frozen models `RefineTrivial.run` and `RefineCells.run`, applied to
the contents the C passes them through its struct, as the callees see them in memory (cut
through bytes: `cutI`, `cutW`, `wrap32`), with their results cut the same way, so the
assembly can call the proved routines and every model state is the decoding of memory. The model mirrors the C loop by loop on decoded contents (`int` arrays as
`Nat → Int`, `set` arrays as `Nat → BitVec 64`, indexed by element). The init loop is given
in closed form (every entry it zeroes). It returns `none` outside its domain (`Dom`), when a
pass returns `none`, when the hint or the chosen splitter is not below `n`, when a label is
not below `n` at a splitting step (`ADDELEMENT` and the passes index by labels), and when the
main loop runs out of its fuel `4n + 8` (HexGraphIso's `refine`'s fuel, which
`Spec/RefineFuel.lean` shows is never exhausted on its states).
-/

namespace NautyVerified.RefineCore

open NautyVerified.RefineCells (upd mash bit addElt delElt isElt cellEnd)

/-- The inputs `refine_core` only reads. `g k` is the `k`th word of the graph. -/
structure Par where
  n : Nat
  m : Nat
  level : Int
  g : Nat → BitVec 64

/-- The contents `refine_core` reads and writes, and the scalars of its main loop
(`hint`, `maxpos`, `longcode`, which are locals of the C function: their entry values
are ignored). -/
structure St where
  lab : Nat → Int
  ptn : Nat → Int
  count : Nat → Int
  active : Nat → BitVec 64
  workset : Nat → BitVec 64
  /-- `bucket[0 .. n+2)`. -/
  bucket : Nat → Int
  workperm : Nat → Int
  /-- `posp = bucket + (n + 2)`, `posp[0 .. n)`. -/
  posp : Nat → Int
  numcells : Int
  hint : Int
  maxpos : Int
  longcode : Nat

/-- Every label is a vertex. -/
def LabOk (n : Nat) (lab : Nat → Int) : Prop := ∀ i < n, 0 ≤ lab i ∧ lab i < n

instance (n : Nat) (lab : Nat → Int) : Decidable (LabOk n lab) :=
  inferInstanceAs (Decidable (∀ i < n, _))

/-- The domain of the model, on the entry contents. `last` makes every scan of `ptn`
(the cell scan and `split2`) stop below `n`; `n < 2^30` keeps `split1 + split2` and the
passes' bounds within `int`; `numcells` is the cell count the passes increment. -/
structure Dom (P : Par) (s : St) : Prop where
  n_pos : 0 < P.n
  n_lt : P.n < 2 ^ 30
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  last : s.ptn (P.n - 1) ≤ P.level
  lab : LabOk P.n s.lab
  numcells : 0 ≤ s.numcells ∧ s.numcells + P.n < 2 ^ 31

instance (P : Par) (s : St) : Decidable (Dom P s) :=
  if h : 0 < P.n ∧ P.n < 2 ^ 30 ∧ P.n ≤ 64 * P.m ∧ 64 * P.m < 2 ^ 31 ∧
      s.ptn (P.n - 1) ≤ P.level ∧ LabOk P.n s.lab ∧
      (0 ≤ s.numcells ∧ s.numcells + P.n < 2 ^ 31) then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_lt, d.n_le, d.m_lt, d.last, d.lab, d.numcells⟩

/-! ## The init loop and the cell scan -/

/-- `f` with the entries below `k` set to `0`. -/
def zeroBelow (f : Nat → Int) (k : Nat) : Nat → Int := fun i => if i < k then 0 else f i

/-- `for (i = 0; i < n; ++i) { count[i] = 0; workperm[i] = 0; bucket[i] = 0;
bucket[n+2+i] = 0; } bucket[n] = 0; bucket[n+1] = 0; count[0] = n;` -/
def init (P : Par) (s : St) : St :=
  { s with count := upd (zeroBelow s.count P.n) 0 P.n, workperm := zeroBelow s.workperm P.n,
           bucket := zeroBelow s.bucket (P.n + 2), posp := zeroBelow s.posp P.n }

/-- The cell scan `for (cell1 = j; cell1 < n; cell1 = cell2 + 1) { for (cell2 = cell1;
ptn[cell2] > level; ++cell2) {} posp[cell1] = cell2; if (cell1 != cell2) if (cell1 != 0)
{ count[cell1] = n; count[prev] = cell1; prev = cell1; } }`, with at most `k` cells left.
Returns `count` and `posp`; `none` if the walk does not end within `k` cells. -/
def scan (P : Par) (ptn : Nat → Int) :
    Nat → Nat → Nat → (Nat → Int) → (Nat → Int) → Option ((Nat → Int) × (Nat → Int))
  | 0, cell1, _, count, posp => if cell1 < P.n then none else some (count, posp)
  | k + 1, cell1, prev, count, posp =>
    if cell1 < P.n then
      let cell2 := cellEnd ptn P.level (P.n - cell1) cell1
      let posp := upd posp cell1 cell2
      if cell1 ≠ cell2 ∧ cell1 ≠ 0 then
        scan P ptn k (cell2 + 1) cell1 (upd (upd count cell1 P.n) prev cell1) posp
      else scan P ptn k (cell2 + 1) prev count posp
    else some (count, posp)

/-! ## The splitter choice -/

/-- `nextelement(set, m, v - 1)`: the least element `≥ v` of the set held in `m` words, at
most `k` steps (a step skips a whole zero word from its first bit). -/
def nextElt (a : Nat → BitVec 64) (m : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, v =>
    if v < 64 * m then
      if v % 64 = 0 ∧ a (v / 64) = 0 then nextElt a m k (v + 64)
      else if isElt a v then some v else nextElt a m k (v + 1)
    else none

/-- `(split1 = hint, ISELEMENT(active,split1)) || (split1 = nextelement(active,M,split1)) >= 0
|| (split1 = nextelement(active,M,-1)) >= 0`, for `0 ≤ hint`. -/
def pick (m : Nat) (active : Nat → BitVec 64) (hint : Nat) : Option Nat :=
  if isElt active hint then some hint else
  match nextElt active m (64 * m + 1) (hint + 1) with
  | some v => some v
  | none => nextElt active m (64 * m + 1) 0

/-! ## The splitting step -/

/-- `for (i = j; i < j + k; ++i) ADDELEMENT(workset, lab[i]);` -/
def addLabs (lab : Nat → Int) : Nat → Nat → (Nat → BitVec 64) → Nat → BitVec 64
  | 0, _, ws => ws
  | k + 1, i, ws => addLabs lab k (i + 1) (addElt ws (lab i).toNat)

/-- `for (wlo = k; workset[wlo] == 0; ++wlo) {}`, at most `f` steps. -/
def lowNZ (ws : Nat → BitVec 64) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if ws k = 0 then lowNZ ws f (k + 1) else k

/-- `for (wn = k; workset[wn-1] == 0; --wn) {}`, at most `f` steps. -/
def highNZ (ws : Nat → BitVec 64) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if ws (k - 1) = 0 then highNZ ws f (k - 1) else k

/-! ## The callees' view

Each callee reads its regions from memory and the core reads back what it wrote, so the
callee's inputs and the core's state after the call are the contents cut through bytes: an
`int` wrapped to 32 bits, an `int` array zero from its length on, a word array zero from its
length on (`Cut.lean`: `cutI n f = intAt (ints f n)`, `cutW m f = wordAt (words f m)`). -/

/-- An `int` as stored and loaded again: wrapped to 32 bits (`Cut.wrap32_eq`:
`intAt (intBytes v) 0 = wrap32 v`). -/
def wrap32 (v : Int) : Int :=
  let u := v % 2 ^ 32
  if u < 2 ^ 31 then u else u - 2 ^ 32

/-- An `int` array of length `n` as stored and loaded again. -/
def cutI (n : Nat) (f : Nat → Int) : Nat → Int := fun i => if i < n then wrap32 (f i) else 0

/-- A word array of length `m` as stored and loaded again. -/
def cutW (m : Nat) (f : Nat → BitVec 64) : Nat → BitVec 64 := fun k => if k < m then f k else 0

/-- The trivial pass for the splitter `split1` (`refine_trivial` on the fields refine
fills), on the cut contents, its results cut. -/
def trivial (P : Par) (split1 : Nat) (s : St) : Option St :=
  match RefineTrivial.run ⟨P.n, P.m, P.level, split1, cutW (P.m * P.n) P.g⟩
      ⟨cutI P.n s.lab, cutI P.n s.ptn, cutI P.n s.count, cutW P.m s.active, wrap32 s.numcells,
       wrap32 s.hint, s.longcode, cutI P.n s.posp⟩ with
  | none => none
  | some t => some { s with lab := cutI P.n t.lab, ptn := cutI P.n t.ptn,
                            count := cutI P.n t.count, active := cutW P.m t.active,
                            numcells := wrap32 t.numcells, hint := wrap32 t.hint,
                            longcode := t.longcode, posp := cutI P.n t.posp }

/-- The nontrivial pass for the splitter `[split1, split2]`: `EMPTYSET(workset,m)`, the
splitter's labels added, the window `wlo`, `wn`, `MASH(longcode, split2-split1+1)` and
`refine_cells` on the fields refine fills, on the cut contents, its results cut. -/
def nontrivial (P : Par) (split1 split2 : Nat) (s : St) : Option St :=
  let ws := addLabs s.lab (split2 + 1 - split1) split1 (fun k => if k < P.m then 0 else s.workset k)
  let wlo := lowNZ ws P.m 0
  let wn := highNZ ws P.m P.m - wlo
  let s := { s with workset := ws, longcode := mash s.longcode (split2 + 1 - split1) }
  match RefineCells.run ⟨P.n, P.m, wlo, wn, P.level, cutW (P.m * P.n) P.g, cutW P.m ws⟩
      ⟨cutI P.n s.lab, cutI P.n s.ptn, cutI P.n s.count, cutI (P.n + 2) s.bucket,
       cutI P.n s.workperm, cutW P.m s.active, wrap32 s.numcells, wrap32 s.hint,
       wrap32 s.maxpos, s.longcode, cutI P.n s.posp⟩ with
  | none => none
  | some c => some { s with lab := cutI P.n c.lab, ptn := cutI P.n c.ptn,
                            count := cutI P.n c.count, bucket := cutI (P.n + 2) c.bucket,
                            workperm := cutI P.n c.workperm, active := cutW P.m c.active,
                            numcells := wrap32 c.numcells, hint := wrap32 c.hint,
                            maxpos := wrap32 c.maxpos, longcode := c.longcode,
                            posp := cutI P.n c.posp }

/-- One iteration of the main loop for the chosen `split1`: `DELELEMENT(active,split1)`,
`split2` by the `ptn` scan, `MASH(longcode, split1+split2)` and the pass. `none` if
`split1` or `split2` is not below `n` (the scan would leave `ptn`), or a label is not a
vertex. -/
def step (P : Par) (split1 : Nat) (s : St) : Option St :=
  if ¬ split1 < P.n then none else
  if ¬ LabOk P.n s.lab then none else
  let s := { s with active := delElt s.active split1 }
  let split2 := cellEnd s.ptn P.level (P.n - split1) split1
  if ¬ split2 < P.n then none else
  let s := { s with longcode := mash s.longcode (split1 + split2) }
  if split1 = split2 then trivial P split1 s else nontrivial P split1 split2 s

/-- `while (*numcells < n && <pick>) { ... }`, with fuel `k`; `none` when the fuel runs out
while `*numcells < n`, or when `hint` is not below `n`. -/
def loop (P : Par) : Nat → St → Option St
  | 0, s => if s.numcells < P.n then none else some s
  | k + 1, s =>
    if s.numcells < P.n then
      if ¬ (0 ≤ s.hint ∧ s.hint < P.n) then none else
      match pick P.m s.active s.hint.toNat with
      | none => some s
      | some split1 =>
        match step P split1 s with
        | none => none
        | some s => loop P k s
    else some s

/-- `refine_core` on its domain: the final state, whose `longcode` is
`MASH(longcode, *numcells)`, and the returned code `CLEANUP(longcode)`. -/
def run (P : Par) (s : St) : Option (Int × St) :=
  if Dom P s then
    let s := init P s
    match scan P s.ptn P.n 0 0 s.count s.posp with
    | none => none
    | some (count, posp) =>
      let s := { s with count, posp, longcode := s.numcells.toNat, hint := 0, maxpos := 0 }
      match loop P (4 * P.n + 8) s with
      | none => none
      | some s =>
        if s.numcells < 0 then none else
        let lc := mash s.longcode s.numcells.toNat
        some ((lc % 32767 : Nat), { s with longcode := lc })
  else none

/-! ## Bytes

The routine's regions, as byte lists (each byte a `Nat` below 256), in the order the
external semantics lists them: the graph (`8mn` bytes, read), `lab`, `ptn` (`4n`),
`*numcells` (4), `count` (`4n`), `active`, `workset` (`8m`), `bucket` (`4(n+2)`),
`workperm` (`4n`), `posp` (`4n`, at `bucket + (n + 2)`) and the scratch (`scratchLen`
bytes: the save area and the two callee structs), all written but the graph. The scratch's
new contents are all zero, whatever its entry contents. The other inputs are the `int`
fields `level`, `m`, `n`. -/

open NautyVerified.RefineCells (intAt wordAt intBytes ints words)

/-- The scratch: `long save[16]` (128 bytes), `struct nv_cells` (112) and
`struct nv_triv` (88). -/
def scratchLen : Nat := 328

/-- The model's inputs from the scalar fields and the region bytes. -/
def decode (level m n : Int) : List (List Nat) → Option (Par × St)
  | [g, lab, ptn, nc, count, active, ws, bucket, wp, posp, _] =>
    if 0 ≤ m ∧ 0 ≤ n then
      some ({ n := n.toNat, m := m.toNat, level, g := wordAt g },
            { lab := intAt lab, ptn := intAt ptn, count := intAt count, active := wordAt active,
              workset := wordAt ws, bucket := intAt bucket, workperm := intAt wp,
              posp := intAt posp, numcells := intAt nc 0, hint := 0, maxpos := 0,
              longcode := 0 })
    else none
  | _ => none

/-- The new contents of every region (the graph unchanged, the scratch zero). -/
def encode (P : Par) (s : St) (ins : List (List Nat)) : List (List Nat) :=
  [ins.getD 0 [], ints s.lab P.n, ints s.ptn P.n, intBytes s.numcells, ints s.count P.n,
   words s.active P.m, words s.workset P.m, ints s.bucket (P.n + 2), ints s.workperm P.n,
   ints s.posp P.n, List.replicate scratchLen 0]

/-- `refine_core` on bytes: the returned code and the new region contents. -/
def onBytes (level m n : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode level m n ins with
  | some (P, s) => (run P s).map fun (c, s') => (c, encode P s' ins)
  | none => none

end NautyVerified.RefineCore
