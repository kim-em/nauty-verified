import NautyVerified.Proofs.Sparse.BestcellSgCore.Model

/-!
Test scaffolding (`bcsg_model_test.sh`): checks `BestcellSgCore.onBytes` on the calls of
`bestcell_sg_core` that `bcsg_trace.inc` dumped. For each record: the decoded inputs satisfy
`Dom`, the run succeeds, and it returns the C's result and exactly the C's after-state bytes
of `w1 .. w4` (and the C left `lab`, `ptn` unchanged, which `encode` assumes).

Small calls (`n ≤ 200`, `elen ≤ 4096`) go through `onBytes` itself. Every call also goes
through `run`'s phases with the state tabulated after each (`fastRun`: `scan`, `zero`, then
`cellLoop` unrolled into its `cellStep`s, which is `cellLoop`'s definition), on the inputs
decoded into arrays (extensionally `decode`'s functions: `uAt`/`sAt` read `0` past the
bytes, as the tables do); on the small calls the two are compared. Prints one line per
failure and a summary line `records N ok K fail F small S maxn M maxelen L cov c0 c1 ...`
(the number of checked records that took each of `bcsg_trace.py`'s paths).
-/

open NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (arr)

def hexVal (c : UInt8) : UInt8 :=
  if c ≤ 57 then c - 48 else c - 87

def unhex (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [0:b.size / 2] do
    out := out.push (16 * hexVal b[2 * i]! + hexVal b[2 * i + 1]!)
  return out

def ints (s : String) : List Int := (s.splitOn " ").filterMap String.toInt?

def uAtB (bs : ByteArray) (w i : Nat) : Nat :=
  (List.range w).foldr (fun j acc => (bs.get! (w * i + j)).toNat + 256 * acc) 0

def s32B (bs : ByteArray) (i : Nat) : Int :=
  let u := uAtB bs 4 i
  if u < 2 ^ 31 then (u : Int) else (u : Int) - 2 ^ 32

def look {α : Type} [Inhabited α] (a : Array α) (d : α) (i : Nat) : α :=
  if h : i < a.size then a[i] else d

/-- The `int` array of `bs` (`bs.size / 4` entries), `0` past it. -/
def intsF (bs : ByteArray) : IO (Nat → Int) := do
  let a ← IO.lazyPure fun _ => Array.ofFn (n := bs.size / 4) fun i => s32B bs i
  return look a 0

def u64F (bs : ByteArray) : IO (Nat → Nat) := do
  let a ← IO.lazyPure fun _ => Array.ofFn (n := bs.size / 8) fun i => uAtB bs 8 i
  return look a 0

/-- `f` tabulated on `[0, len)`: extensionally `f`. In `IO`, so that the table is built once. -/
def tab (f : Nat → Int) (len : Nat) : IO (Nat → Int) := do
  let a ← IO.lazyPure fun _ => Array.ofFn (n := len) fun i => f i
  return fun i => if h : i < a.size then a[i] else f i

def tabSt (n : Nat) (s : St) : IO St := do
  return { w1 := ← tab s.w1 n, w2 := ← tab s.w2 n, w3 := ← tab s.w3 n, w4 := ← tab s.w4 n }

/-- `run` on `Dom`, phase by phase with the state tabulated in between. -/
def fastRun (P : Par) (s : St) : IO (Option (Int × St)) := do
  match scan P (P.n + 1) 0 0 s with
  | none => return none
  | some (nnt, s) =>
    let s ← tabSt P.n s
    if nnt = 0 then return some (P.n, s)
    let mut s ← tabSt P.n (zero nnt 0 s)
    let mut jm : Nat × Int := (0, -1)
    for i in [0:nnt] do
      if jm.2 ≥ (nnt : Int) then break
      let r := cellStep P i jm s
      jm := r.1
      s ← tabSt P.n r.2
    return some (s.w1 jm.1, s)

def firstDiff (a b : List Nat) : Option Nat :=
  if a == b then none else
  let a := a.toArray; let b := b.toArray
  ((List.range (max a.size b.size)).find? fun i => a[i]? != b[i]?)

def wnames : List String := ["w1", "w2", "w3", "w4"]

def bl (b : ByteArray) : List Nat := b.toList.map (·.toNat)

def check (idx : Nat) (g : ByteArray × ByteArray × ByteArray) (hdr : List Int)
    (ins : List ByteArray) (ret : Int) (outs : List ByteArray) : IO (Option String) := do
  match hdr with
  | [elen, level, n] =>
    if ¬ (0 ≤ elen ∧ 0 ≤ n) then return some s!"record {idx}: decode failed"
    let (gv, gd, ge) := g
    if gv.size ≠ 8 * n.toNat ∨ gd.size ≠ 4 * n.toNat ∨ ge.size ≠ 4 * elen.toNat then
      return some s!"record {idx}: graph sizes"
    let ib := fun i => ins.getD i ByteArray.empty
    let ob := fun i => outs.getD i ByteArray.empty
    if bl (ib 0) ≠ bl (ob 0) ∨ bl (ib 1) ≠ bl (ob 1) then
      return some s!"record {idx}: the C changed lab or ptn"
    let P : Par := { n := n.toNat, level, elen := elen.toNat, v := ← u64F gv, d := ← intsF gd,
                     e := ← intsF ge, lab := ← intsF (ib 0), ptn := ← intsF (ib 1) }
    let s : St := { w1 := ← intsF (ib 2), w2 := ← intsF (ib 3), w3 := ← intsF (ib 4),
                    w4 := ← intsF (ib 5) }
    if ¬ Dom P then return some s!"record {idx}: Dom fails"
    let fast : Option (Int × List (List Nat)) := (← fastRun P s).map fun (r, s') =>
      (r, [arr 4 s'.w1 P.n, arr 4 s'.w2 P.n, arr 4 s'.w3 P.n, arr 4 s'.w4 P.n])
    let small := n ≤ 200 ∧ elen ≤ 4096
    if small then
      let lins := [bl gv, bl gd, bl ge] ++ (List.range 6).map fun i => bl (ib i)
      let slow : Option (Int × List (List Nat)) :=
        (onBytes elen level n lins).map fun (r, outs) => (r, outs.drop 5)
      if slow ≠ fast then return some s!"record {idx}: tabulated run differs from onBytes"
    return match fast with
      | none => some s!"record {idx}: run failed (the scan's fuel)"
      | some (r, outs') =>
        if r ≠ ret then some s!"record {idx}: result {r} vs C {ret}"
        else
          let bad := (List.range 4).filterMap fun k =>
            match firstDiff (outs'.getD k []) (bl (ob (k + 2))) with
            | none => none
            | some i => some s!"{wnames.getD k "?"}@{i}"
          if bad.isEmpty then none else some s!"record {idx}: differs at {bad}"
  | _ => return some s!"record {idx}: bad header"

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines (args.getD 0 "")).toList
  let mut rest := lines
  let mut idx := 0
  let mut ok := 0
  let mut fail := 0
  let mut nsmall := 0
  let mut cov : Array Nat := #[]
  let mut tot := ""
  let mut maxn := 0
  let mut maxel := 0
  let mut g : ByteArray × ByteArray × ByteArray := (.empty, .empty, .empty)
  while true do
    match rest with
    | [] => break
    | l :: ls =>
      if l.startsWith "T " then tot := l; rest := ls; continue
      if l.startsWith "G " then
        g := (unhex (ls.getD 0 ""), unhex (ls.getD 1 ""), unhex (ls.getD 2 ""))
        rest := ls.drop 3; continue
      if !l.startsWith "R " then rest := ls; continue
      let hdr := ints (l.drop 2).toString
      let ins := (ls.take 6).map unhex
      let a := ints ((ls.getD 6 "").drop 2).toString
      let outs := ((ls.drop 7).take 6).map unhex
      rest := ls.drop 14
      maxn := max maxn (hdr.getD 2 0).toNat
      maxel := max maxel (hdr.getD 0 0).toNat
      if hdr.getD 2 0 ≤ 200 ∧ hdr.getD 0 0 ≤ 4096 then nsmall := nsmall + 1
      let c := (a.drop 1).map fun x => if x > 0 then 1 else 0
      if cov.isEmpty then cov := Array.replicate c.length 0
      cov := (cov.zip c.toArray).map fun (x, y) => x + y
      match ← check idx g hdr ins (a.getD 0 0) outs with
      | none => ok := ok + 1
      | some msg => fail := fail + 1; IO.println msg
      idx := idx + 1
  IO.println s!"calls/totals: {tot}"
  IO.println s!"records {idx} ok {ok} fail {fail} small {nsmall} maxn {maxn} maxelen {maxel} cov {cov.toList}"
  return if fail = 0 then 0 else 1
