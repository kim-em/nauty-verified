import NautyVerified.Proofs.Sparse.RefineSg.Model

/-!
Test scaffolding (`sg_model_test.sh`): checks `RefineSg.onBytes` on the calls of
`refine_sg_pure` that `sg_trace.inc` dumped. For each record: the decoded entry state
satisfies `Dom`, `run` succeeds, and `onBytes` returns the C's `longcode` and exactly the
C's after-state bytes (`onBytes` itself on small calls; on larger ones `run` on the
decoded state with its functions tabulated and re-tabulated after each splitter
(`runTab`), then `encode`). Prints one line per failure and a summary line
`records N ok K fail F noinit I maxn M cov c0 c1 ...` (the number of checked records that took each of
`sg_trace.py`'s paths).
-/

open NautyVerified.Sparse.RefineSg

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : List Nat := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Nat := Array.mkEmpty (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (16 * hexVal cs[2 * i]! + hexVal cs[2 * i + 1]!)
  return out.toList

def ints (s : String) : List Int := (s.splitOn " ").filterMap String.toInt?

def firstDiff (a b : List Nat) : Option Nat :=
  ((List.range (max a.length b.length)).find? fun i => a[i]? != b[i]?)

def names : List String :=
  ["lab", "ptn", "active", "v", "d", "e", "cst", "act", "hits", "hcl", "vm1", "vm2", "tail"]

def mkTab {α : Type} (f : Nat → α) (len : Nat) : Array α := Array.ofFn (n := len) fun i => f i

def look {α : Type} (a : Array α) (f : Nat → α) (i : Nat) : α :=
  if h : i < a.size then a[i] else f i

/-- `f` tabulated on `[0, len)`: extensionally `f`, without the cost of re-decoding. In
`IO`, so that the table is built once (a pure definition would be eta-expanded by the
compiler and rebuild it at every lookup). -/
def tab {α : Type} (f : Nat → α) (len : Nat) : IO (Nat → α) := do
  let a ← IO.lazyPure fun _ => mkTab f len
  return look a f

/-- `decode`'s parameters with every function tabulated (extensionally equal). -/
def fastP (P : Par) : IO Par := do
  return { P with v := ← tab P.v P.n, d := ← tab P.d P.n, e := ← tab P.e P.elen }

/-- A state with every function tabulated (extensionally the identity). -/
def retab (P : Par) (s : St) : IO St := do
  return { s with lab := ← tab s.lab P.n, ptn := ← tab s.ptn P.n, active := ← tab s.active P.m,
                  cst := ← tab s.cst P.n, act := ← tab s.act P.n, hits := ← tab s.hits P.n,
                  hcl := ← tab s.hcl P.n, vm1 := ← tab s.vm1 P.vm1sz, vm2 := ← tab s.vm2 P.vm2sz,
                  stk := ← tab s.stk 80 }

/-- `mainLoop` with the state re-tabulated after each `step`: `mainLoop P f s` unfolds to
exactly this recursion, and `retab` is extensionally the identity, so it computes the
same; it only keeps the `upd` chains to one splitter's writes. -/
def mainLoopTab (P : Par) : Nat → St → IO (Option St)
  | 0, s => return if s.nactive > 0 ∧ s.numcells < P.n then none else some s
  | f + 1, s => do
    if s.nactive > 0 ∧ s.numcells < P.n then
      match step P s with
      | none => return none
      | some s => mainLoopTab P f (← retab P s)
    else return some s

/-- `run` with `mainLoopTab` (see there). -/
def runTab (P : Par) (s : St) : IO (Option St) := do
  if Dom P s then
    let s ← if P.init then retab P { s with cst := starts P s.lab s.ptn P.n 0 s.cst } else pure s
    return (← mainLoopTab P (s.nactive + P.n + 1) s).map fun s =>
      { s with longcode := mash s.longcode s.numcells }
  else return none

/-- Checks a record: `onBytes` itself when the call is small, otherwise `runTab` on the
tabulated decoded state followed by `encode` (the same function, extensionally). -/
def check (idx : Nat) (hdr : List Int) (ins : List (List Nat)) (ret : Int) (outs : List (List Nat)) :
    IO (Option String) := do
  match hdr with
  | [vm1sz, vm2sz, elen, lc, level, n, m, na, init] =>
    match decode vm1sz vm2sz elen lc level n m na init ins with
    | none => return some s!"record {idx}: decode failed"
    | some (P, s) =>
      if ¬ Dom P s then return some s!"record {idx}: Dom fails"
      let small := n ≤ 100 ∧ elen ≤ 600
      let P' ← fastP P
      let tabbed := (← runTab P' (← retab P' s)).map fun s'' => (s''.longcode, encode P' s'' ins)
      let res := if small then onBytes vm1sz vm2sz elen lc level n m na init ins else tabbed
      if small ∧ res ≠ tabbed then return some s!"record {idx}: runTab differs from onBytes"
      return match res with
        | none => some s!"record {idx}: run failed (a guard or fuel)"
        | some (lc', outs') =>
          if (lc' : Int) ≠ ret then some s!"record {idx}: longcode {lc'} vs C {ret}"
          else
            let bad := (List.range 13).filterMap fun r =>
              match firstDiff (outs'.getD r []) (outs.getD r []) with
              | none => none
              | some i => some s!"{names.getD r "?"}@{i}"
            if bad.isEmpty then none else some s!"record {idx}: differs at {bad}"
  | _ => return some s!"record {idx}: bad header"

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines (args.getD 0 "")).toList
  let mut rest := lines
  let mut idx := 0
  let mut ok := 0
  let mut fail := 0
  let mut cov : Array Nat := #[]
  let mut tot := ""
  let mut noinit := 0
  let mut maxn := 0
  while true do
    match rest with
    | [] => break
    | l :: ls =>
      if l.startsWith "T " then tot := l; rest := ls; continue
      if !l.startsWith "R " then rest := ls; continue
      let hdr := ints (l.drop 2).toString
      let ins := (ls.take 13).map unhex
      let aLine := ls.getD 13 ""
      let a := ints (aLine.drop 2).toString
      let outsRaw := (ls.drop 14).take 13
      let outs := (List.range 13).map fun r =>
        let o := outsRaw.getD r ""
        if o == "-" then ins.getD r [] else unhex o
      rest := ls.drop 28
      let ret := a.headD 0
      if hdr.getD 8 1 == 0 then noinit := noinit + 1
      maxn := max maxn (hdr.getD 5 0).toNat
      let c := (a.drop 1).map fun x => if x > 0 then 1 else 0
      if cov.isEmpty then cov := Array.replicate c.length 0
      cov := (cov.zip c.toArray).map fun (x, y) => x + y
      match ← check idx hdr ins ret outs with
      | none => ok := ok + 1
      | some msg => fail := fail + 1; IO.println msg
      idx := idx + 1
  IO.println s!"calls/totals: {tot}"
  IO.println s!"records {idx} ok {ok} fail {fail} noinit {noinit} maxn {maxn} cov {cov.toList}"
  return if fail = 0 then 0 else 1
