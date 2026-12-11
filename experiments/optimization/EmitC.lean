import Candidate

open Lean NautyVerified.Build NautyVerified.Optimization.Candidate

def main : IO UInt32 := do
  match compileJson dense.fresh dense.program with
  | .error e =>
    IO.eprintln e
    return 1
  | .ok asm =>
    IO.FS.writeFile "asm.json" asm.compress
    let names := dense.names.map fun (i, k) => Json.arr #[.str (toString i), .str (asmName k)]
    IO.FS.writeFile "names.json" (Json.arr names.toArray).compress
    return 0
