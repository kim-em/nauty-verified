import HexGraphIso.Nauty.Search.Refine
import Cases

def main : IO Unit := do
  for c in automCases do
    let rows := c.rows.map (Hex.GraphIso.Nauty.VSet.ofList (n := c.rows.size))
    IO.println (if Hex.GraphIso.Nauty.isautom ⟨rows⟩ c.perm then 1 else 0)
