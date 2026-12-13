import NautyVerified.Proofs.RefineCells.Model

/-!
# The model of `refine_trivial`

`refine_trivial` (`c/opt/naugraph.c`) is refine's pass for a singleton splitting cell
`{lab[split1]}`, in clist's form: it walks the list of cells kept in `count` and keeps the
list up to date. On track 2 it is replaced by `asm/refine_trivial.S` (`experiments/hybrid`).
This file is the meeting point of three proofs: the C function against the model (Clight),
the assembly against the model (Kraken), and the model against HexGraphIso's
`refineTrivial` (pure).

The model mirrors the C loop by loop on decoded contents (`int` arrays as `Nat → Int`,
`set` arrays as `Nat → BitVec 64`, indexed by element): the list walk (`cells`), the cell
end read from `posp = bucket + (n + 2)` (`St.posp`), the swap partition (`part`, HexGraphIso's
`splitCellLoop` with its fuel), the split with the hint rule (`split`, HexGraphIso's
`trivialSplit`) and the relink. The splitter row is fixed at entry from `lab[split1]`.
It returns `none` outside its domain (`Dom`), when a link of the list does not move
forward (`count[cell1] ≤ cell1`), and when a cell end `posp[cell1]` is not in `[cell1, n)`,
where the C function's behaviour is not claimed. On a split the routine stores
`posp[cell1] = c2; posp[c1] = cell2`; `ptn` is only written.
-/

namespace NautyVerified.RefineTrivial

open NautyVerified.RefineCells (upd mash bit addElt isElt)

/-- The inputs `refine_trivial` only reads. `g k` is the `k`th word of the graph. -/
structure Par where
  n : Nat
  m : Nat
  level : Int
  split1 : Nat
  g : Nat → BitVec 64

/-- The contents `refine_trivial` reads and writes. -/
structure St where
  lab : Nat → Int
  ptn : Nat → Int
  count : Nat → Int
  active : Nat → BitVec 64
  numcells : Int
  hint : Int
  longcode : Nat
  /-- Each listed cell's end, kept in `posp = bucket + (n + 2)`. -/
  posp : Nat → Int

/-- The domain of the model, on the entry contents. `last` is no longer used by the
routine (it reads each cell's end from `posp`). The assembly relies on `lab` (each label indexes a bit of the row) and on
`split1 < n`; `numcells` keeps `++*numcells` from wrapping (at most `n` splits). -/
structure Dom (P : Par) (s : St) : Prop where
  n_pos : 0 < P.n
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  split1 : P.split1 < P.n
  last : s.ptn (P.n - 1) ≤ P.level
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  numcells : 0 ≤ s.numcells ∧ s.numcells + P.n < 2 ^ 31
  longcode : s.longcode < 32768

instance (P : Par) (s : St) : Decidable (Dom P s) :=
  if h : 0 < P.n ∧ P.n ≤ 64 * P.m ∧ 64 * P.m < 2 ^ 31 ∧ P.split1 < P.n ∧
      s.ptn (P.n - 1) ≤ P.level ∧ (∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n) ∧
      (0 ≤ s.numcells ∧ s.numcells + P.n < 2 ^ 31) ∧ s.longcode < 32768 then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_le, d.m_lt, d.split1, d.last, d.lab, d.numcells,
      d.longcode⟩

/-- The splitter row `GRAPHROW(g, v, m)` of the vertex `v`, word by word. -/
def row (P : Par) (v : Nat) : Nat → BitVec 64 := fun k => P.g (v * P.m + k)

/-- The swap partition `while (c1 <= c2) { labc1 = lab[c1]; if (ISELEMENT(gptr,labc1))
++c1; else { lab[c1] = lab[c2]; lab[c2] = labc1; --c2; } }`, with at most `k` steps
(HexGraphIso's `splitCellLoop`). Returns `(lab, c1, c2)`. -/
def part (gr : Nat → BitVec 64) : Nat → (Nat → Int) → Int → Int → (Nat → Int) × Int × Int
  | 0, lab, c1, c2 => (lab, c1, c2)
  | k + 1, lab, c1, c2 =>
    if c1 ≤ c2 then
      let labc1 := lab c1.toNat
      if isElt gr labc1.toNat then part gr k lab (c1 + 1) c2
      else part gr k (upd (upd lab c1.toNat (lab c2.toNat)) c2.toNat labc1) c1 (c2 - 1)
    else (lab, c1, c2)

/-- Whether the partition of `[cell1, cell2]` ended in a split: `c2 >= cell1 && c1 <= cell2`. -/
abbrev Splits (cell1 cell2 : Nat) (c1 c2 : Int) : Prop := (cell1 : Int) ≤ c2 ∧ c1 ≤ cell2

/-- The split of `[cell1, cell2]` after the partition ended at `c1`, `c2` (HexGraphIso's
`trivialSplit`): `ptn[c2] = level`, `posp[cell1] = c2; posp[c1] = cell2`, the code, the
count, and the smaller fragment (or the second one if `cell1` is active) made active, with
the hint on a singleton. -/
def split (level : Int) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) : St :=
  if Splits cell1 cell2 c1 c2 then
    let s := { s with ptn := upd s.ptn c2.toNat level,
                      posp := upd (upd s.posp cell1 c2) c1.toNat cell2,
                      longcode := mash s.longcode c2.toNat, numcells := s.numcells + 1 }
    if isElt s.active cell1 || decide (c2 - cell1 ≥ cell2 - c1) then
      { s with active := addElt s.active c1.toNat, hint := if c1 = cell2 then c1 else s.hint }
    else
      { s with active := addElt s.active cell1, hint := if c2 = cell1 then cell1 else s.hint }
  else s

/-- The list walk `for (cell1 = j; cell1 < n; cell1 = next)` from `cell1` with the last kept
listed start `prev`, at most `k` listed cells left, for the splitter row `gr`. `count[c]`
links the listed cell starts (`Refine/CellList.lean`). A listed singleton other than `0` is
unlinked (`count[prev] = next`); a nonsingleton cell `[cell1, cell2]` is partitioned and, if
it splits, its second fragment `c1` is linked in after it (`count[c1] = next;
count[cell1] = c1; prev = c1`), otherwise `prev = cell1`. `none` if a link does not move
forward, a cell end `posp[cell1]` is not in `[cell1, n)`, or the walk does not end within
`k` cells. -/
def cells (P : Par) (gr : Nat → BitVec 64) : Nat → Nat → Nat → St → Option St
  | 0, cell1, _, s => if cell1 < P.n then none else some s
  | k + 1, cell1, prev, s =>
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      let e := s.posp cell1
      if ¬ ((cell1 : Int) ≤ e ∧ e < P.n) then none else
      let cell2 := e.toNat
      if cell1 = cell2 then
        cells P gr k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
        let r := part gr (cell2 - cell1 + 2) s.lab cell1 cell2
        let s := split P.level cell1 cell2 r.2.1 r.2.2 { s with lab := r.1 }
        if Splits cell1 cell2 r.2.1 r.2.2 then
          cells P gr k next.toNat r.2.1.toNat
            { s with count := upd (upd s.count r.2.1.toNat next) cell1 r.2.1 }
        else cells P gr k next.toNat cell1 s
    else some s

/-- `refine_trivial` on its domain: the row of `lab[split1]` is taken at entry. -/
def run (P : Par) (s : St) : Option St :=
  if Dom P s then cells P (row P (s.lab P.split1).toNat) (P.n + 1) 0 0 s else none

/-! ## Bytes

The routine's regions, as byte lists (each byte a `Nat` below 256), in the order the
external semantics lists them: the graph (`8mn` bytes, read), `lab`, `ptn` (`4n`),
`*numcells` (4), `count` (`4n`), `active` (`8m`), the struct's `hint` (4) and `posp`
(`4n`, at `bucket + (n + 2)`). The other
inputs are the `int` fields `level`, `m`, `n`, `split1` and the `long` field `longcode`.
The byte helpers are `RefineCells`'. -/

open NautyVerified.RefineCells (intAt wordAt intBytes ints words)

/-- The model's inputs from the scalar fields and the region bytes. -/
def decode (level m n split1 longcode : Int) : List (List Nat) → Option (Par × St)
  | [g, lab, ptn, nc, count, active, h, posp] =>
    if 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ split1 ∧ 0 ≤ longcode then
      some ({ n := n.toNat, m := m.toNat, level, split1 := split1.toNat, g := wordAt g },
            { lab := intAt lab, ptn := intAt ptn, count := intAt count, active := wordAt active,
              numcells := intAt nc 0, hint := intAt h 0, longcode := longcode.toNat,
              posp := intAt posp })
    else none
  | _ => none

/-- The new contents of every region (the graph unchanged). -/
def encode (P : Par) (s : St) (ins : List (List Nat)) : List (List Nat) :=
  [ins.getD 0 [], ints s.lab P.n, ints s.ptn P.n, intBytes s.numcells, ints s.count P.n,
   words s.active P.m, intBytes s.hint, ints s.posp P.n]

/-- `refine_trivial` on bytes: the returned `longcode` and the new region contents. -/
def onBytes (level m n split1 longcode : Int) (ins : List (List Nat)) :
    Option (Nat × List (List Nat)) :=
  match decode level m n split1 longcode ins with
  | some (P, s) => (run P s).map fun s' => (s'.longcode, encode P s' ins)
  | none => none

end NautyVerified.RefineTrivial
