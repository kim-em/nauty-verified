import NautyVerified.Proofs.RefineCore.Model

/-!
Test scaffolding (`rc_model_test.sh`): checks `RefineCore.onBytes` on the calls of
`refine`'s body that `rc_trace.inc` dumped. For each record: the decoded inputs satisfy
`Dom`, `run` succeeds, and `onBytes` returns the C's code and exactly the C's after-state
bytes in every region but the scratch (whose new contents the model fixes to zero; the C
copy has none). On small calls `onBytes` itself runs; on larger ones the same `run` with the
state's functions tabulated before each main-loop iteration (`runT`, extensionally `run`:
each table agrees with the function it replaces everywhere); on small calls both run and are
compared. Prints one line per failure and a summary line
`records N ok K fail F maxn M cov c0 c1 ...` (the number of checked records that took each
of `rc_trace.py`'s paths).
-/

open NautyVerified.RefineCore
open NautyVerified.RefineCells (mash)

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

def names : List String :=
  ["g", "lab", "ptn", "numcells", "count", "active", "workset", "bucket", "workperm", "posp"]

def mkTab {α : Type} (f : Nat → α) (len : Nat) : Array α := Array.ofFn (n := len) fun i => f i

def look {α : Type} (a : Array α) (f : Nat → α) (i : Nat) : α :=
  if h : i < a.size then a[i] else f i

/-- `f` tabulated on `[0, len)`: extensionally `f`. In `IO`, so that the table is built once. -/
def tab {α : Type} (f : Nat → α) (len : Nat) : IO (Nat → α) := do
  let a ← IO.lazyPure fun _ => mkTab f len
  return look a f

def tabSt (P : Par) (s : St) : IO St := do
  return { s with lab := ← tab s.lab P.n, ptn := ← tab s.ptn P.n, count := ← tab s.count P.n,
                  active := ← tab s.active P.m, workset := ← tab s.workset P.m,
                  bucket := ← tab s.bucket (P.n + 2), workperm := ← tab s.workperm P.n,
                  posp := ← tab s.posp P.n }

/-- `loop` with the state tabulated before each iteration. -/
def loopT (P : Par) : Nat → St → IO (Option St)
  | 0, s => return loop P 0 s
  | k + 1, s => do
    let s ← tabSt P s
    if s.numcells < P.n then
      if ¬ (0 ≤ s.hint ∧ s.hint < P.n) then return none else
      match pick P.m s.active s.hint.toNat with
      | none => return some s
      | some split1 =>
        match step P split1 s with
        | none => return none
        | some s => loopT P k s
    else return some s

/-- `run` with `loopT`. -/
def runT (P : Par) (s : St) : IO (Option (Int × St)) := do
  if Dom P s then
    let s ← tabSt P (init P s)
    match scan P s.ptn P.n 0 0 s.count s.posp with
    | none => return none
    | some (count, posp) =>
      let s := { s with count, posp, longcode := s.numcells.toNat, hint := 0, maxpos := 0 }
      match ← loopT P (4 * P.n + 8) s with
      | none => return none
      | some s =>
        let lc := mash s.longcode s.numcells.toNat
        return some ((lc % 32767 : Nat), { s with longcode := lc })
  else return none

def check (idx : Nat) (hdr : List Int) (ins : List (List Nat)) (ret : Int)
    (outs : List (List Nat)) : IO (Option String) := do
  match hdr with
  | [level, m, n] =>
    match decode level m n ins with
    | none => return some s!"record {idx}: decode failed"
    | some (P, s) =>
      if ¬ Dom P s then return some s!"record {idx}: Dom fails"
      let small := n ≤ 100
      let P' := { P with g := ← tab P.g (P.m * P.n) }
      let s' ← tabSt P s
      let tabbed := (← runT P' s').map fun (r, s'') => (r, encode P' s'' ins)
      let res := if small then onBytes level m n ins else tabbed
      if small ∧ res ≠ tabbed then return some s!"record {idx}: tabulated run differs from onBytes"
      return match res with
        | none => some s!"record {idx}: run failed"
        | some (r, outs') =>
          if r ≠ ret then some s!"record {idx}: code {r} vs C {ret}"
          else
            let bad := (List.range 10).filterMap fun r =>
              match firstDiff (outs'.getD r []) (outs.getD r []) with
              | none => none
              | some i => some s!"{names.getD r "?"}@{i}"
            let bad := if outs'.getD 10 [] = List.replicate scratchLen 0 then bad else bad ++ ["scratch"]
            if bad.isEmpty then none else some s!"record {idx}: differs at {bad}"
  | _ => return some s!"record {idx}: bad header"

/-- The 8 dumped arrays as the model's 11 regions: `bucket`'s `2n+2` ints split into
`bucket` (`n+2`) and `posp` (`n`), and a scratch of zeros. -/
def regionsOf (g : List Nat) (n : Nat) (ls : List String) : List (List Nat) :=
  let a := ls.map unhex
  let bk := a.getD 6 []
  g :: (a.take 6) ++ [bk.take (4 * (n + 2)), a.getD 7 [], bk.drop (4 * (n + 2)),
    List.replicate scratchLen 0]

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines (args.getD 0 "")).toList
  let mut rest := lines
  let mut idx := 0
  let mut ok := 0
  let mut fail := 0
  let mut cov : Array Nat := #[]
  let mut tot := ""
  let mut maxn := 0
  let mut g : List Nat := []
  while true do
    match rest with
    | [] => break
    | l :: ls =>
      if l.startsWith "T " then tot := l; rest := ls; continue
      if l.startsWith "G " then g := unhex (l.drop 2).toString; rest := ls; continue
      if !l.startsWith "R " then rest := ls; continue
      let hdr := ints (l.drop 2).toString
      let n := (hdr.getD 2 0).toNat
      let ins := regionsOf g n (ls.take 8)
      let a := ints ((ls.getD 8 "").drop 2).toString
      let outs := regionsOf g n ((ls.drop 9).take 8)
      rest := ls.drop 17
      maxn := max maxn n
      let c := (a.drop 1).map fun x => if x > 0 then 1 else 0
      if cov.isEmpty then cov := Array.replicate c.length 0
      cov := (cov.zip c.toArray).map fun (x, y) => x + y
      match ← check idx hdr ins (a.getD 0 0) outs with
      | none => ok := ok + 1
      | some msg => fail := fail + 1; IO.println msg
      idx := idx + 1
  IO.println s!"calls/totals: {tot}"
  IO.println s!"records {idx} ok {ok} fail {fail} maxn {maxn} cov {cov.toList}"
  return if fail = 0 then 0 else 1
