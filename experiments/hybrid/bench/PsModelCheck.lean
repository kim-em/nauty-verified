import NautyVerified.Proofs.PermsetCore.Model

/-!
Test scaffolding (`ps_model_test.sh`): checks `PermsetCore.onBytes` on the calls of
`permset_core` that `ps_trace.inc` dumped. For each record: the decoded inputs satisfy
`Dom`, `run` succeeds, and `onBytes` returns the C's result and exactly the C's after-state
bytes of all three regions (`onBytes` itself on small calls; on larger ones `run` on the
decoded inputs with their functions tabulated, then `encode`, and on small calls both,
compared), and nautil's `permset` agreed with `permset_core` ("P 1"). Prints one line per
failure and a summary line `records N ok K fail F maxn M cov c0 c1 ...` (the number of
checked records that took each of `ps_trace.py`'s paths).
-/

open NautyVerified.PermsetCore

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
  if a == b then none else
  let a := a.toArray; let b := b.toArray
  ((List.range (max a.size b.size)).find? fun i => a[i]? != b[i]?)

def names : List String := ["set1", "set2", "perm"]

def mkTab {α : Type} (f : Nat → α) (len : Nat) : Array α := Array.ofFn (n := len) fun i => f i

def look {α : Type} (a : Array α) (f : Nat → α) (i : Nat) : α :=
  if h : i < a.size then a[i] else f i

/-- `f` tabulated on `[0, len)`: extensionally `f`. In `IO`, so that the table is built once. -/
def tab {α : Type} (f : Nat → α) (len : Nat) : IO (Nat → α) := do
  let a ← IO.lazyPure fun _ => mkTab f len
  return look a f

def leAt (bs : Array Nat) (o w : Nat) : Nat :=
  (List.range w).foldr (fun j acc => bs.getD (o + j) 0 + 256 * acc) 0

def wordsTab (bs : Array Nat) (len : Nat) : IO (Nat → BitVec 64) :=
  tab (fun k => BitVec.ofNat 64 (leAt bs (8 * k) 8)) len

def intsTab (bs : Array Nat) (len : Nat) : IO (Nat → Int) :=
  tab (fun i => let u := leAt bs (4 * i) 4; if u < 2 ^ 31 then (u : Int) else (u : Int) - 2 ^ 32) len

/-- `decode`'s inputs with every function tabulated from the byte arrays. -/
def fastP (P : Par) (ins : List (List Nat)) : IO Par := do
  let a := fun i => (ins.getD i []).toArray
  let s1 ← wordsTab (a 0) P.m
  let perm ← intsTab (a 2) P.n
  return { P with set1 := fun k => if k < P.m then s1 k else P.set1 k,
                  perm := fun i => if i < P.n then perm i else P.perm i }

def check (idx : Nat) (hdr : List Int) (ins : List (List Nat)) (ret : Int)
    (outs : List (List Nat)) : IO (Option String) := do
  match hdr with
  | [m, n, _] =>
    match decode m n ins with
    | none => return some s!"record {idx}: decode failed"
    | some P =>
      let P' ← fastP P ins
      if ¬ Dom P' then return some s!"record {idx}: Dom fails"
      let small := n ≤ 80
      if small then
        if ¬ Dom P then return some s!"record {idx}: Dom fails (untabulated)"
      let tabbed := (run P').map fun s => ((0 : Int), encode P ins s)
      let res := if small then onBytes m n ins else tabbed
      if small then
        if res ≠ tabbed then return some s!"record {idx}: tabulated run differs from onBytes"
      return match res with
        | none => some s!"record {idx}: run failed (fuel)"
        | some (r, outs') =>
          if r ≠ ret then some s!"record {idx}: result {r} vs C {ret}"
          else
            let bad := (List.range 3).filterMap fun r =>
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
  let mut maxn := 0
  while true do
    match rest with
    | [] => break
    | l :: ls =>
      if l.startsWith "T " then tot := l; rest := ls; continue
      if !l.startsWith "R " then rest := ls; continue
      let hdr := ints (l.drop 2).toString
      let ins := (ls.take 3).map unhex
      let a := ints ((ls.getD 3 "").drop 2).toString
      let outs := ((ls.drop 4).take 3).map unhex
      let same := ls.getD 7 ""
      rest := ls.drop 9
      maxn := max maxn (hdr.getD 1 0).toNat
      let c := (a.drop 1).map fun x => if x > 0 then 1 else 0
      if cov.isEmpty then cov := Array.replicate c.length 0
      cov := (cov.zip c.toArray).map fun (x, y) => x + y
      let r ← if same != "P 1" then pure (some s!"record {idx}: permset differs from permset_core")
        else check idx hdr ins (a.getD 0 0) outs
      match r with
      | none => ok := ok + 1
      | some msg => fail := fail + 1; IO.println msg
      idx := idx + 1
  IO.println s!"calls/totals: {tot}"
  IO.println s!"records {idx} ok {ok} fail {fail} maxn {maxn} cov {cov.toList}"
  return if fail = 0 then 0 else 1
