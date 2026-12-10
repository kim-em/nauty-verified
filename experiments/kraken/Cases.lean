/-- All labelled simple graphs and all permutations on three vertices, and two
    65-vertex cases that exercise a neighbour in the second setword. -/
structure AutomCase where
  rows : Array (List Nat)
  perm : Array Nat

def automCases : List AutomCase := Id.run do
  let mut cases := []
  for mask in [:8] do
    let edge := fun (i j : Nat) =>
      i != j && mask.testBit (min i j + max i j - 1)
    let rows := ((List.range 3).map fun i => (List.range 3).filter (edge i)).toArray
    for perm in [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]] do
      cases := { rows, perm := perm.toArray } :: cases
  let rows := (List.range 65).toArray.map fun i => if i == 0 then [64] else if i == 64 then [0] else []
  let perm := (List.range 65).toArray
  return [⟨#[], #[]⟩] ++ cases.reverse ++ [⟨rows, perm⟩, ⟨rows, (perm.set! 1 64).set! 64 1⟩]
