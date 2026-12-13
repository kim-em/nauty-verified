import HexGraphIso.Nauty.Search.Refine
import Track4.Fn.T3Refine.ModelCE

/-! Trace checker (CM): for every record of a `rtrace` file, HexGraphIso's `refine`, the
iteration-1 model `Track3.Refine.run` and the iteration-6 model `Track3.Refine.runE` on the
recorded inputs against the recorded outputs; and EndInv at every main-loop head of `runE`.

Speed: the models' arrays are closure chains (`upd`), so a read costs the number of writes
since the array was built. The checker evaluates `run`/`runE` through `runG`/`runChk`, copies
that tabulate the state (`flatSt`, the identity: `flatSt_eq`) at every main-loop head and, inside
a pass, at a cell head once `T` members were walked since the last tabulation (`sched`), and
that evaluate a nonsingleton cell by `ntCellS` (`ntCell` with a strict `place`/`copy` and the
`workperm` window tabulated before the copy; `ntCellS_eq`). Proved, no sorry:
`runG_eq : runG P T s = run P s` and `runChk_eq : (runChk P T s).1 = runE P s`, so the values
compared are exactly `run`'s and `runE`'s for every `T`. `(runChk P T s).2` is EndInv at every
main-loop head reached (checker-side only). With `--direct=N` the plain `run`/`runE` are also
evaluated for records with `n ≤ N` (cross-check of the compiled code, reported separately). -/

open Hex.GraphIso.Nauty

namespace CM
open Track3.Refine

structure Rec where
  idx : Nat
  level : Nat
  nc : Nat
  m : Nat
  n : Nat
  lab : Array Nat
  ptn : Array Nat
  act : Array UInt64
  onc : Nat
  ocode : Nat
  olab : Array Nat
  optn : Array Nat
  oact : Array UInt64

def parseHex (s : String) : UInt64 :=
  s.foldl (fun a c => a * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87).toUInt64) 0

def toks (l : String) : List String := (l.splitOn " ").filter (· ≠ "")

def ints (l : String) : Array Nat := ((toks l).drop 1).toArray.map fun t => t.toInt!.toNat
def hexs (l : String) : Array UInt64 := ((toks l).drop 1).toArray.map parseHex

def elems (ws : Array UInt64) (n : Nat) : List Nat :=
  (List.range n).filter fun v => (ws[v / 64]! >>> (63 - (v % 64)).toUInt64) &&& 1 == 1

def toVSet (n : Nat) (ws : Array UInt64) : VSet n := VSet.ofList (elems ws n)

/-! ## Tabulation (the identity) -/

/-- `f` with its values on `[0, a.size)` read from `a`. -/
@[noinline] def tab {α : Type} (a : Array α) (f : Nat → α) : Nat → α :=
  fun i => if h : i < a.size then a[i] else f i

/-- The table of `f` on `[0, N)`. -/
@[noinline] def mkArr {α : Type} (N : Nat) (f : Nat → α) : Array α :=
  Array.ofFn (n := N) fun i => f i.val

/-- `f` tabulated on `[0, N)`. (Not a `def flat N f : Nat → α := tab (mkArr N f) f`: the
compiler eta-expands such a definition to arity 3, so every read `flat N f i` would rebuild the
table, and the nested tables of successive iterations multiply: that was the slowdown of P1's
`runFlat`. Here the table is built once, when the state is built.) -/
theorem tab_mkArr {α : Type} (N : Nat) (f : Nat → α) : tab (mkArr N f) f = f := by
  funext i
  unfold tab mkArr
  by_cases h : i < (Array.ofFn (n := N) fun j => f j.val).size
  · simp
  · simp only [h]; rfl

def flatSt (P : Par) (s : St) : St :=
  { s with
    lab := tab (mkArr P.n s.lab) s.lab, ptn := tab (mkArr P.n s.ptn) s.ptn,
    count := tab (mkArr (P.n + 3) s.count) s.count,
    bucket := tab (mkArr (P.n + 3) s.bucket) s.bucket,
    workperm := tab (mkArr P.n s.workperm) s.workperm,
    active := tab (mkArr P.m s.active) s.active, ws := tab (mkArr P.m s.ws) s.ws }

theorem flatSt_eq (P : Par) (s : St) : flatSt P s = s := by
  simp only [flatSt, tab_mkArr]

/-! ## `run` through the tabulated loop -/

/-- `loop`, with the state tabulated before each iteration. -/
def loopFlat (P : Par) : Nat → St → Option St
  | 0, s => loop P 0 s
  | k + 1, s0 =>
    let s := flatSt P s0
    if s.numcells < P.n then
      match pick P.m s.active s.hint.toNat with
      | none => some s
      | some split1 =>
        let split2 := cellEnd s.ptn P.level (P.n - split1) split1
        let s := { s with active := delElt s.active split1,
                          longcode := Track3.Refine.mash s.longcode (split1 + split2) }
        match pass P split1 split2 s with
        | none => none
        | some s => loopFlat P k s
    else some s

theorem loopFlat_eq (P : Par) (k : Nat) (s : St) : loopFlat P k s = loop P k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [loopFlat, loop, flatSt_eq]
    split
    · cases hp : pick P.m s.active s.hint.toNat with
      | none => rfl
      | some split1 => simp only; split <;> simp_all
    · rfl

def runFlat (P : Par) (s : St) : Option (St × Nat) :=
  let count := build P s.ptn P.n 0 0 (upd s.count 0 P.n)
  let s := { s with count, hint := 0, maxpos := 0, longcode := s.numcells.toNat }
  match loopFlat P (4 * P.n + 8) s with
  | none => none
  | some s =>
    let lc := Track3.Refine.mash s.longcode s.numcells.toNat
    some ({ s with longcode := lc }, Track3.Refine.cleanup lc)

theorem runFlat_eq (P : Par) (s : St) : runFlat P s = run P s := by
  simp only [runFlat, run, loopFlat_eq]; rfl

/-! ## A strict `place`

`place`'s `p := bucket[b]` is used only under the closures of the inlined `upd`s, where the
compiler recomputes it at every read: a read of `workperm` then costs (layers) x (depth of
`bucket`). `placeS` writes through the non-inlined `updS` (strict in the value); it is `place`
(`placeS_eq`), and `ntCellS` is `ntCell` through it (`ntCellS_eq`). -/

/-- `f` with its values on `[lo, lo + a.size)` read from `a`. -/
@[noinline] def tabR {α : Type} (lo : Nat) (a : Array α) (f : Nat → α) : Nat → α :=
  fun i => if h : lo ≤ i ∧ i - lo < a.size then a[i - lo] else f i

@[noinline] def mkArrR {α : Type} (lo L : Nat) (f : Nat → α) : Array α :=
  Array.ofFn (n := L) fun i => f (lo + i.val)

theorem tabR_mkArrR {α : Type} (lo L : Nat) (f : Nat → α) : tabR lo (mkArrR lo L f) f = f := by
  funext i
  unfold tabR mkArrR
  by_cases h : lo ≤ i ∧ i - lo < (Array.ofFn (n := L) fun j => f (lo + j.val)).size
  · simp only [h, and_self, dite_true, Array.getElem_ofFn]
    congr 1; omega
  · simp only [h]; rfl

@[noinline] def updS {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := upd f i v

def placeS (count lab : Nat → Int) : Nat → Nat → (Nat → Int) → (Nat → Int) →
    (Nat → Int) × (Nat → Int)
  | 0, _, bucket, workperm => (bucket, workperm)
  | k + 1, i, bucket, workperm =>
    let b := (count i).toNat
    let p := bucket b
    placeS count lab k (i + 1) (updS bucket b (p + 1)) (updS workperm p.toNat (lab i))

theorem placeS_eq (count lab : Nat → Int) (k : Nat) :
    ∀ i bucket workperm, placeS count lab k i bucket workperm = place count lab k i bucket workperm := by
  induction k with
  | zero => intro i bucket workperm; rfl
  | succ k ih => intro i bucket workperm; simp only [placeS, place, updS, ih]

def copyS (workperm : Nat → Int) : Nat → Nat → (Nat → Int) → Nat → Int
  | 0, _, lab => lab
  | k + 1, i, lab => copyS workperm k (i + 1) (updS lab i (workperm i))

theorem copyS_eq (workperm : Nat → Int) (k : Nat) :
    ∀ i lab, copyS workperm k i lab = copy workperm k i lab := by
  induction k with
  | zero => intro i lab; rfl
  | succ k ih => intro i lab; simp only [copyS, copy, updS, ih]

def ntCellS (P : Par) (sp : Spl) (cell1 cell2 : Nat) (s : St) : Option (St × Bool) :=
  match members P s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 with
  | none => none
  | some (count, bucket, bmin, bmax) =>
    if bmin = bmax then
      some ({ s with count, bucket, longcode := Track3.Refine.mash s.longcode (bmin + cell1) }, false)
    else
    let r := scan P.level cell1 cell2 (bmax + 1 - bmin) bmin
      { c1 := cell1, maxcell := -1, bucket, ptn := s.ptn, active := s.active,
        numcells := s.numcells, hint := s.hint, maxpos := s.maxpos, longcode := s.longcode }
    let len := cell2 + 1 - cell1
    let (bucket, workperm) := placeS count s.lab len cell1 r.bucket s.workperm
    let workperm := tabR cell1 (mkArrR cell1 len workperm) workperm
    let lab := copyS workperm len cell1 s.lab
    let active := if isElt r.active cell1 then r.active
      else delElt (addElt r.active cell1) r.maxpos.toNat
    some ({ s with lab, ptn := r.ptn, count, bucket, workperm, active, numcells := r.numcells,
                   hint := r.hint, maxpos := r.maxpos, longcode := r.longcode }, true)

theorem ntCellS_eq (P : Par) (sp : Spl) (cell1 cell2 : Nat) (s : St) :
    ntCellS P sp cell1 cell2 s = ntCell P sp cell1 cell2 s := by
  simp only [ntCellS, ntCell, placeS_eq, copyS_eq, tabR_mkArrR]; rfl

/-! ## The `E` walks with tabulation inside a pass

`trivCellsF`/`ntCellsF` are `trivCellsE`/`ntCellsE` with the state tabulated (`flatSt`, the
identity) at a cell head once the nonsingleton cells walked since the last tabulation have
`≥ T` members in total (`w` counts them); `passF` is `passE` through them. -/

/-- The tabulation schedule: `(state, w)` at a cell head. -/
@[inline] def sched (P : Par) (T w : Nat) (s : St) : St × Nat :=
  if T ≤ w then (flatSt P s, 0) else (s, w)

theorem sched_fst (P : Par) (T w : Nat) (s : St) : (sched P T w s).1 = s := by
  unfold sched; split <;> simp [flatSt_eq]

def trivCellsF (P : Par) (v T : Nat) : Nat → Nat → Nat → Nat → St → Option St
  | _, 0, cell1, prev, s => trivCellsE P v 0 cell1 prev s
  | w0, k + 1, cell1, prev, s0 =>
    let s := (sched P T w0 s0).1
    let w := (sched P T w0 s0).2
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      if s.ptn cell1 ≤ P.level then
        trivCellsF P v T w k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match endAt P s.count cell1 with
      | none => none
      | some cell2 =>
      match split P v (cell2 + 1 - cell1) s.lab cell1 cell2 with
      | none => none
      | some (lab, c1, c2) =>
        let r := trivSplitE P cell1 cell2 next c1 c2 { s with lab := lab }
        trivCellsF P v T (w + (cell2 + 1 - cell1)) k next.toNat r.2 r.1
    else some s

theorem trivCellsF_eq (P : Par) (v T : Nat) (k : Nat) :
    ∀ w cell1 prev s, trivCellsF P v T w k cell1 prev s = trivCellsE P v k cell1 prev s := by
  induction k with
  | zero => intro w cell1 prev s; rfl
  | succ k ih =>
    intro w cell1 prev s
    simp only [trivCellsF, trivCellsE, sched_fst, ih]; rfl

def ntCellsF (P : Par) (sp : Spl) (T : Nat) : Nat → Nat → Nat → Nat → St → Option St
  | _, 0, cell1, prev, s => ntCellsE P sp 0 cell1 prev s
  | w0, k + 1, cell1, prev, s0 =>
    let s := (sched P T w0 s0).1
    let w := (sched P T w0 s0).2
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      if s.ptn cell1 ≤ P.level then
        ntCellsF P sp T w k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match endAt P s.count cell1 with
      | none => none
      | some cell2 =>
      match ntCellS P sp cell1 cell2 s with
      | none => none
      | some (s', false) =>
        ntCellsF P sp T (w + (cell2 + 1 - cell1)) k next.toNat cell1
          { s' with count := upd (upd s'.count cell1 next) (cell1 + 1) cell2 }
      | some (s', true) =>
        let r := relinkE P s'.ptn cell1 cell2 next (cell2 + 1 - cell1) cell1 cell1
          (upd s'.count cell1 next)
        ntCellsF P sp T (w + (cell2 + 1 - cell1)) k next.toNat r.2 { s' with count := r.1 }
    else some s

theorem ntCellsF_eq (P : Par) (sp : Spl) (T : Nat) (k : Nat) :
    ∀ w cell1 prev s, ntCellsF P sp T w k cell1 prev s = ntCellsE P sp k cell1 prev s := by
  induction k with
  | zero => intro w cell1 prev s; rfl
  | succ k ih =>
    intro w cell1 prev s
    simp only [ntCellsF, ntCellsE, sched_fst, ih, ntCellS_eq]; rfl

def passF (P : Par) (T split1 split2 : Nat) (s : St) : Option St :=
  if split1 = split2 then
    trivCellsF P (s.lab split1).toNat T 0 (P.n + 1) 0 0 s
  else
    let ws := wsFill s.lab (split2 + 1 - split1) split1 (wsClear P.m s.ws)
    let wlo := wsLo ws P.m 0
    let wn := wsHi ws P.m P.m - wlo
    let sp : Spl := { wlo, wn, pair := split2 = split1 + 1,
                      v1 := (s.lab split1).toNat, v2 := (s.lab split2).toNat }
    ntCellsF P sp T T (P.n + 1) 0 0
      { s with ws, longcode := Track3.Refine.mash s.longcode (split2 - split1 + 1) }

theorem passF_eq (P : Par) (T split1 split2 : Nat) (s : St) :
    passF P T split1 split2 s = passE P split1 split2 s := by
  simp only [passF, passE, trivCellsF_eq, ntCellsF_eq]

/-! ## The old model's walks with the same tabulation -/

def trivCellsG (P : Par) (v T : Nat) : Nat → Nat → Nat → Nat → St → Option St
  | _, 0, cell1, prev, s => trivCells P v 0 cell1 prev s
  | w0, k + 1, cell1, prev, s0 =>
    let s := (sched P T w0 s0).1
    let w := (sched P T w0 s0).2
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      let cell2 := cellEnd s.ptn P.level (P.n - cell1) cell1
      if cell1 = cell2 then
        trivCellsG P v T w k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match split P v (cell2 + 1 - cell1) s.lab cell1 cell2 with
      | none => none
      | some (lab, c1, c2) =>
        let r := trivSplit P cell1 cell2 next c1 c2 { s with lab := lab }
        trivCellsG P v T (w + (cell2 + 1 - cell1)) k next.toNat r.2 r.1
    else some s

theorem trivCellsG_eq (P : Par) (v T : Nat) (k : Nat) :
    ∀ w cell1 prev s, trivCellsG P v T w k cell1 prev s = trivCells P v k cell1 prev s := by
  induction k with
  | zero => intro w cell1 prev s; rfl
  | succ k ih =>
    intro w cell1 prev s
    simp only [trivCellsG, trivCells, sched_fst, ih]; rfl

def ntCellsG (P : Par) (sp : Spl) (T : Nat) : Nat → Nat → Nat → Nat → St → Option St
  | _, 0, cell1, prev, s => ntCells P sp 0 cell1 prev s
  | w0, k + 1, cell1, prev, s0 =>
    let s := (sched P T w0 s0).1
    let w := (sched P T w0 s0).2
    if cell1 < P.n then
      let next := s.count cell1
      if next ≤ (cell1 : Int) then none else
      let cell2 := cellEnd s.ptn P.level (P.n - cell1) cell1
      if cell1 = cell2 then
        ntCellsG P sp T w k next.toNat prev
          (if cell1 = 0 then s else { s with count := upd s.count prev next })
      else
      match ntCellS P sp cell1 cell2 s with
      | none => none
      | some (s', _) =>
        let r := relink P s'.ptn cell1 cell2 next (cell2 + 1 - cell1) cell1 cell1
          (upd s'.count cell1 next)
        ntCellsG P sp T (w + (cell2 + 1 - cell1)) k next.toNat r.2 { s' with count := r.1 }
    else some s

theorem ntCellsG_eq (P : Par) (sp : Spl) (T : Nat) (k : Nat) :
    ∀ w cell1 prev s, ntCellsG P sp T w k cell1 prev s = ntCells P sp k cell1 prev s := by
  induction k with
  | zero => intro w cell1 prev s; rfl
  | succ k ih =>
    intro w cell1 prev s
    simp only [ntCellsG, ntCells, sched_fst, ih, ntCellS_eq]; rfl

def passG (P : Par) (T split1 split2 : Nat) (s : St) : Option St :=
  if split1 = split2 then
    trivCellsG P (s.lab split1).toNat T 0 (P.n + 1) 0 0 s
  else
    let ws := wsFill s.lab (split2 + 1 - split1) split1 (wsClear P.m s.ws)
    let wlo := wsLo ws P.m 0
    let wn := wsHi ws P.m P.m - wlo
    let sp : Spl := { wlo, wn, pair := split2 = split1 + 1,
                      v1 := (s.lab split1).toNat, v2 := (s.lab split2).toNat }
    ntCellsG P sp T T (P.n + 1) 0 0
      { s with ws, longcode := Track3.Refine.mash s.longcode (split2 - split1 + 1) }

theorem passG_eq (P : Par) (T split1 split2 : Nat) (s : St) :
    passG P T split1 split2 s = pass P split1 split2 s := by
  simp only [passG, pass, trivCellsG_eq, ntCellsG_eq]

/-- `loop`, with the state tabulated before each iteration and inside the passes. -/
def loopG (P : Par) (T : Nat) : Nat → St → Option St
  | 0, s => loop P 0 s
  | k + 1, s0 =>
    let s := flatSt P s0
    if s.numcells < P.n then
      match pick P.m s.active s.hint.toNat with
      | none => some s
      | some split1 =>
        let split2 := cellEnd s.ptn P.level (P.n - split1) split1
        let s := { s with active := delElt s.active split1,
                          longcode := Track3.Refine.mash s.longcode (split1 + split2) }
        match passG P T split1 split2 s with
        | none => none
        | some s => loopG P T k s
    else some s

theorem loopG_eq (P : Par) (T k : Nat) (s : St) : loopG P T k s = loop P k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [loopG, loop, flatSt_eq, passG_eq]
    split
    · cases hp : pick P.m s.active s.hint.toNat with
      | none => rfl
      | some split1 => simp only; split <;> simp_all
    · rfl

def runG (P : Par) (T : Nat) (s : St) : Option (St × Nat) :=
  let count := build P s.ptn P.n 0 0 (upd s.count 0 P.n)
  let s := { s with count, hint := 0, maxpos := 0, longcode := s.numcells.toNat }
  match loopG P T (4 * P.n + 8) s with
  | none => none
  | some s =>
    let lc := Track3.Refine.mash s.longcode s.numcells.toNat
    some ({ s with longcode := lc }, Track3.Refine.cleanup lc)

theorem runG_eq (P : Par) (T : Nat) (s : St) : runG P T s = run P s := by
  simp only [runG, run, loopG_eq]; rfl

/-! ## `runE` through the tabulated loop, with EndInv at every head -/

/-- EndInv: for every cell start `c < n` (`c = 0` or `ptn[c-1] <= level`) with
`ptn[c] > level`, `count[c+1] = cellEnd(c)`. -/
def endInv (P : Par) (s : St) : Bool :=
  (List.range P.n).all fun c =>
    if (c = 0 ∨ s.ptn (c - 1) ≤ P.level) ∧ s.ptn c > P.level then
      s.count (c + 1) == (cellEnd s.ptn P.level (P.n - c) c : Int)
    else true

/-- `loopE`, with the state tabulated before each iteration, and EndInv asserted at every
loop head (second component: it held at all heads reached). -/
def loopChk (P : Par) (T : Nat) : Nat → St → Option St × Bool
  | 0, s => (loopE P 0 s, endInv P s)
  | k + 1, s0 =>
    let s := flatSt P s0
    let ok := endInv P s
    if s.numcells < P.n then
      match pick P.m s.active s.hint.toNat with
      | none => (some s, ok)
      | some split1 =>
        let s := { s with active := delElt s.active split1 }
        match split2E P s split1 with
        | none => (none, ok)
        | some split2 =>
        let s := { s with longcode := Track3.Refine.mash s.longcode (split1 + split2) }
        match passF P T split1 split2 s with
        | none => (none, ok)
        | some s => let r := loopChk P T k s; (r.1, ok && r.2)
    else (some s, ok)

theorem loopChk_eq (P : Par) (T k : Nat) (s : St) : (loopChk P T k s).1 = loopE P k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [loopChk, loopE, flatSt_eq, passF_eq]
    split
    · cases hp : pick P.m s.active s.hint.toNat with
      | none => rfl
      | some split1 =>
        simp only
        cases hq : split2E P { s with active := delElt s.active split1 } split1 with
        | none => rfl
        | some split2 => simp only; split <;> simp_all
    · rfl

def runChk (P : Par) (T : Nat) (s : St) : Option (St × Nat) × Bool :=
  let count := buildE P s.ptn P.n 0 0 (upd s.count 0 P.n)
  let s := { s with count, hint := 0, maxpos := 0, longcode := s.numcells.toNat }
  let r := loopChk P T (4 * P.n + 8) s
  (match r.1 with
   | none => none
   | some s =>
     let lc := Track3.Refine.mash s.longcode s.numcells.toNat
     some ({ s with longcode := lc }, Track3.Refine.cleanup lc), r.2)

theorem runChk_eq (P : Par) (T : Nat) (s : St) : (runChk P T s).1 = runE P s := by
  simp only [runChk, runE, loopChk_eq]; rfl

/-! ## The check -/

def outOk (r : Rec) : Option (St × Nat) → Bool
  | none => false
  | some (s', code) =>
    code == r.ocode && s'.numcells == r.onc &&
    (List.range r.n).all (fun i => s'.lab i == r.olab[i]! && s'.ptn i == r.optn[i]!) &&
    (List.range r.m).all (fun k => (s'.active k).toNat == (r.oact[k]!).toNat)

/-- Verdicts: hex, run, runE, EndInv, direct run, direct runE (`none` = not evaluated). -/
structure V where
  hex : Bool
  run : Bool
  runE : Bool
  inv : Bool
  drun : Option Bool
  drunE : Option Bool

def checkRec (rows : Array (Array UInt64)) (r : Rec) (direct : Nat) (only : String) : V :=
  let n := r.n
  let ctx : Ctx n := ⟨rows.map (toVSet n)⟩
  let h := refine ctx r.level r.lab r.ptn (toVSet n r.act) r.nc
  let oset := elems r.oact n
  let hok := h.lab == r.olab && h.ptn == r.optn && h.numcells == r.onc && h.longcode == r.ocode &&
    (List.range n).filter (fun v => h.active.mem v) == oset
  let gw : Array (BitVec 64) :=
    (rows.foldl (fun a row => a ++ row) #[]).map fun w => BitVec.ofNat 64 w.toNat
  let P : Par := { n, m := r.m, level := r.level, g := fun k => gw[k]! }
  let s : St :=
    { lab := fun i => (r.lab[i]! : Int), ptn := fun i => (r.ptn[i]! : Int), count := fun _ => 0,
      bucket := fun _ => 0, workperm := fun _ => 0,
      active := fun k => BitVec.ofNat 64 (r.act[k]!).toNat, ws := fun _ => 0,
      numcells := r.nc, hint := 0, maxpos := 0, longcode := 0 }
  let ce := if only = "all" ∨ only = "chk" then runChk P (Nat.sqrt P.n * 2 + 16) s else (some (s, r.ocode), true)
  let ce1 := if only = "all" ∨ only = "chk" then outOk r ce.1 else true
  { hex := if only = "all" ∨ only = "hex" then hok else true,
    run := if only = "all" ∨ only = "run" then outOk r (runG P (Nat.sqrt P.n * 2 + 16) s) else true,
    runE := ce1, inv := ce.2,
    drun := if n ≤ direct then some (outOk r (run P s)) else none,
    drunE := if n ≤ direct then some (outOk r (runE P s)) else none }

def checkFile (path : String) (direct : Nat) (only : String) (maxRec : Nat) : IO Unit := do
  let ls := (← IO.FS.lines path)
  let mut i := 0
  let mut rows : Array (Array UInt64) := #[]
  let mut cnt := 0
  let mut bad : Array Nat := #[0, 0, 0, 0, 0, 0]
  let mut dn := 0
  let mut n0 := 0
  let out ← IO.getStdout
  while i < ls.size && cnt < maxRec do
    let t := toks ls[i]!
    match t with
    | "graph" :: "n" :: n :: _ =>
      let n := n.toNat!
      rows := (List.range n).toArray.map fun v => hexs ls[i + 1 + v]!
      i := i + 1 + n
    | "call" :: idx :: "level" :: lev :: "numcells" :: nc :: "m" :: m :: "n" :: n :: _ =>
      let o := toks ls[i + 5]!
      let r : Rec :=
        { idx := idx.toNat!, level := lev.toNat!, nc := nc.toNat!, m := m.toNat!,
          n := n.toNat!, lab := ints ls[i + 2]!, ptn := ints ls[i + 3]!, act := hexs ls[i + 4]!,
          onc := (o[2]!).toNat!, ocode := (o[4]!).toNat!, olab := ints ls[i + 6]!,
          optn := ints ls[i + 7]!, oact := hexs ls[i + 8]! }
      n0 := r.n
      let t0 ← IO.monoMsNow
      let v := checkRec rows r direct only
      let fl := [v.hex, v.run, v.runE, v.inv, v.drun.getD true, v.drunE.getD true]
      let t1 ← IO.monoMsNow
      let names := ["HEX", "RUN", "RUNE", "ENDINV", "DIRECT-RUN", "DIRECT-RUNE"]
      for (b, nm) in fl.zip names do
        unless b do out.putStrLn s!"{path} call {r.idx}: {nm} MISMATCH"
      bad := (bad.toList.zip fl).toArray.map fun (c, b) => if b then c else c + 1
      if v.drun.isSome then dn := dn + 1
      cnt := cnt + 1
      out.putStrLn s!"rec {path} call {r.idx} n {r.n} ms {t1 - t0} hex {v.hex} run {v.run} runE {v.runE} inv {v.inv} direct {v.drun} {v.drunE}"
      out.flush
      i := i + 10
    | _ => i := i + 1
  out.putStrLn s!"FILE {path} n {n0} records {cnt} hex-bad {bad[0]!} run-bad {bad[1]!} runE-bad {bad[2]!} endinv-bad {bad[3]!} direct {dn} direct-run-bad {bad[4]!} direct-runE-bad {bad[5]!}"

end CM

