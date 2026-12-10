/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The instance list comes from hex-dev/bench/HexGraphIso/Cactus.lean.
-/
import HexGraphIso.Nauty.Search.Search
import HexGraphIso.Families
import HexGraphIso.Random

open Hex Hex.GraphIso Hex.GraphIso.Nauty

private def emit (dir family name : String) {n : Nat} (g : Graph n) : IO Unit := do
  let mut edges := #[]
  for i in List.finRange n do
    for j in List.finRange n do
      if i < j && g.adj i j then edges := edges.push (i.val,j.val)
  let words := #[n] ++ Array.replicate n 0 ++ #[edges.size] ++ edges.flatMap (fun (i,j) => #[i,j])
  IO.FS.writeFile (System.FilePath.mk dir / s!"{family}__{name}.in")
    (String.join (words.toList.map fun w => s!"{w}\n"))

private def corpus (dir : String) : IO Unit := do
  for n in [8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 96, 128, 160,
      192, 224, 255] do
    if (0 < n) then
      emit dir "circulant-12" s!"circulant{n}-1-2"
        (Families.circulant n [1, 2])
  for n in [17, 25, 33, 41, 49, 57, 65, 97, 129, 161, 193, 225] do
    if (0 < n) then
      emit dir "circulant-1248" s!"circulant{n}-1-2-4-8"
        (Families.circulant n [1, 2, 4, 8])
  for a in [3, 4, 5, 6, 7, 8, 10, 12, 14, 15] do
    if (0 < a * a) then
      emit dir "grid" s!"grid{a}x{a}" (Families.grid a a)
  for d in [3, 4, 5, 6, 7] do
    if (0 < 2 ^ d) then
      emit dir "hypercube" s!"q{d}" (Families.hypercube d)
  for m in [5, 6, 7, 8, 9, 12, 15, 17, 20, 22] do
    if (0 < Families.choose m 2) then
      emit dir "kneser" s!"kneser{m}-2" (Families.kneser m 2)
    if (0 < Families.choose m 2) then
      emit dir "johnson" s!"johnson{m}-2" (Families.johnson m 2)
  for q in [13, 17, 29, 37, 41, 53, 61, 73, 89, 113, 149, 181, 229] do
    if (0 < q) then
      emit dir "paley" s!"paley{q}" (Families.paley q)
  for m in [5, 9, 13] do
    if (0 < m * m) then
      emit dir "latin" s!"latin{m}" (Families.latinSquare m)
  let mut g : Random.Gen := ⟨Random.seed1⟩
  for n in [10, 14, 18, 22, 26, 30, 36, 42, 48, 56, 64, 80, 96, 128,
      160, 192, 224, 255] do
    let (mask, g') := Random.gnpMask g n
    g := g'
    if (0 < n) then
      -- the campaign's mask convention: bit `t` is the `t`-th pair
      -- `(i, j)`, `i < j`, in lexicographic order
      emit dir "random" s!"gnp{n}-seed1"
        (Graph.ofRel (n := n) fun i j =>
          decide (i.val < j.val) &&
            mask.testBit (i.val * (n - 1) - i.val * (i.val - 1) / 2 +
              (j.val - i.val - 1)))




private structure Input (n : Nat) where
  rows : Array (VSet n)
  lab : Array Nat
  ends : List Nat

private def parse (n : Nat) (xs : Array Nat) : IO (Input n) := do
  let colors := xs.extract 1 (1+n)
  let ne := xs[n+1]!
  unless n > 0 && xs.size == 2+n+2*ne do throw (IO.userError "bad graph size")
  let mut rows : Array (VSet n) := Array.replicate n .empty
  for e in [:ne] do
    let a := xs[n+2+2*e]!
    let b := xs[n+3+2*e]!
    unless a < b && b < n do throw (IO.userError "expected ordered simple edges")
    rows := rows.modify a (·.insert b)
    rows := rows.modify b (·.insert a)
  let lab := (Array.range n).qsort (fun a b => colors[a]! < colors[b]! || (colors[a]! == colors[b]! && a < b))
  let ends := (List.range n).filter (fun i => i+1 == n || colors[lab[i]!]! != colors[lab[i+1]!]!)
  return ⟨rows, lab, ends⟩

private def search (g : Input n) : TraceRun n × Array Nat :=
  let st := (runState n g.rows g.lab g.ends).2
  (finish ⟨g.rows⟩ st, st.orbits)

private def output (r : TraceRun n) (orbits : Array Nat) : IO Unit := do
  let mut out : Array Int := #[]
  for p in r.emitted do out := out.push 1 ++ p.map Int.ofNat
  let t := r.result
  out := out.push 2 ++ t.canonlab.map Int.ofNat
  out := out.push 3 ++ orbits.map Int.ofNat
  out := out.push 4
  for row in t.canong do
    for w in [:(n+63)/64] do
      let mut word := 0#64
      for j in [:64] do
        if 64*w+j < n && row.mem (64*w+j) then word := word ||| (1#64 <<< (63-j))
      out := out.push word.toInt
  out := out ++ (#[5,t.numorbits,t.numgenerators,t.numnodes,t.numbadleaves,t.maxlevel,t.tctotal,t.canupdates,0] : Array Nat).map Int.ofNat
  IO.print (String.join (out.toList.map fun x => s!"{x}\n"))

def main (args : List String) : IO Unit := do
  if let ["corpus", dir] := args then return ← corpus dir
  let xs ← ((← (← IO.getStdin).readToEnd).splitOn "\n").filterM fun x => pure (!x.isEmpty)
  let vals ← xs.mapM fun x => match x.toNat? with
    | some v => pure v
    | none => throw (IO.userError "invalid integer")
  let n := vals.head!
  let g ← parse n vals.toArray
  let input ← IO.mkRef g
  let warm := search g
  if args.isEmpty then return ← output warm.1 warm.2
  let [count] := args | throw (IO.userError "expected repetition count")
  let some reps := count.toNat? | throw (IO.userError "bad repetitions")
  let sink ← IO.mkRef warm
  let start ← IO.monoNanosNow
  for _ in [:reps] do sink.set (search (← input.get))
  let stop ← IO.monoNanosNow
  unless (← sink.get).1.result.numnodes == warm.1.result.numnodes do throw (IO.userError "unstable result")
  IO.eprintln (stop-start)
  let last ← sink.get
  output last.1 last.2
