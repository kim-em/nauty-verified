import NautyVerified.Build.SparseRTL
import NautyVerified.Build.AllocationCertificateData
import NautyVerified.Build.AllocationRounds
import NautyVerified.Build.ColorWorkRun

open NautyVerified NautyVerified.Build CompCert4Lean Backend Allocator Common.AST

private def countColoring (f : XFunction) : Except String (Nat × Coloring) := do
  let graph := buildInterference config f (← analyzeLiveness f)
  let mut state := initialColoring .empty f graph
  for steps in [:RefineAllocation.colorFuel f state] do
    let next := ColorWorkRun.choose f state
    if next == .done then return (steps, ← assignColors .empty f state)
    state := ColorWorkRun.advance .empty f state next
  throw "coloring exhausted its fuel"

private def worklistSteps (f : RTL.function) (rounds : Nat) : Except String Nat := do
  let .OK types := RTLtyping.type_function config f | throw "type inference failed"
  let (original,_) ← AllocationRounds.clean (← buildXTL config f types)
  let mut spilled : IndexSet := {}
  let mut total := 0
  for round in [:rounds] do
    let (current,_) ← AllocationRounds.prepare original spilled round
    let (steps,colors) ← countColoring current
    total := total + steps
    let needed ← neededSpills current colors
    if needed.isEmpty then
      unless round + 1 == rounds do throw "coloring finished before the reported round"
      return total
    spilled := setUnion spilled needed
  throw "coloring did not finish in the reported rounds"

/-- Profile the allocator on the internal functions retained in the pinned sparse RTL.
The output is TSV, in descending order of RTL instruction count. -/
def main : IO Unit := do
  let mut rows : Array (Nat × String) := #[]
  for (i, d) in sparseRTL.live.prog_defs do
    if let globdef.Gfun (fundef.Internal f) := (d : globdef RTL.fundef Unit) then
      let name := Source.nameLookup Source.sparse.names i
      let n := (Lib.Maps.PTree.elements f.fn_code).length
      let (_,stats) ← IO.ofExcept <| (allocate config .empty f).mapError (fun e => s!"{name}: {e}")
      let steps ← IO.ofExcept <| (worklistSteps f stats.rounds).mapError (fun e => s!"{name}: {e}")
      rows := rows.push (n,s!"{name}\t{n}\t{stats.rounds}\t{steps}\t{stats.spills}\t{stats.reloads}")
  IO.println "function\trtl_instructions\trounds\tcoloring_transitions\tltl_spill_stores\tltl_reloads"
  for (_,row) in rows.toList.mergeSort (fun a b => a.1 >= b.1) do
    IO.println row
