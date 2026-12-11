import ReplayCore
import KernelProgram

private def check (c : AutomCase) (directed : Bool) : IO Unit := do
  let expected := (List.range c.rows.size).all fun i =>
    c.rows[i]!.all fun j => c.rows[c.perm[i]!]!.contains c.perm[j]!
  let result ← checkedReplay (kernelLayout.apply kernelProgram) 0x300000 c directed
  unless result == (if expected then 1 else 0) do throw (IO.userError "wrong automorphism decision")

def main : IO Unit := do
  for c in automCases do check c false
  -- All loop-free directed graphs and permutations on three vertices.
  for mask in [:64] do
    let rows := (List.range 3).toArray.map fun i => (List.range 3).filter fun j =>
      i != j && mask.testBit (2*i + if j < i then j else j-1)
    for p in [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]] do
      check ⟨rows, p.toArray⟩ true
  IO.println s!"{automCases.length + 64*6} Kraken executions matched the graph predicate and restored the caller frame."
