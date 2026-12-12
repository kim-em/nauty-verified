import SparseCandidate

open Lean NautyVerified.Build NautyVerified.Optimization.SparseCandidate

def main : IO UInt32 := do
  match compileJson sparse.fresh sparse.program with
  | .error e =>
    IO.eprintln e
    return 1
  | .ok asm =>
    IO.FS.writeFile "asm.json" asm.compress
    let names := sparse.names.map fun (i, k) => Json.arr #[.str (toString i), .str (asmName k)]
    IO.FS.writeFile "names.json" (Json.arr names.toArray).compress
    return 0
