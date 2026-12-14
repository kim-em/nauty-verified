import NautyVerified.Build.Compile
import NautyVerified.Source.Sparse

/-! `nvCompile [--sparse] OUT_DIR`: write `asm.json`, `names.json` and
`declarations.json` for the linked dense program, or with `--sparse` for the
linked sparse program. -/

open Lean NautyVerified NautyVerified.Build

def main (args : List String) : IO UInt32 := do
  let (sparse, dir) ← match args with
    | [dir] => pure (false, dir)
    | ["--sparse", dir] => pure (true, dir)
    | _ => IO.eprintln "usage: nvCompile [--sparse] OUT_DIR"; return 2
  IO.FS.createDirAll dir
  let (fresh, prog, names, declarations) := if sparse then
      (Source.sparse.fresh, Source.sparse.program, Source.sparse.names, Source.sparse.declarations)
    else (Source.dense.fresh, Source.dense.program, Source.dense.names, Source.dense.declarations)
  match compileJson fresh prog with
  | .error e => IO.eprintln e; return 1
  | .ok asm =>
    IO.FS.writeFile (System.FilePath.mk dir / "asm.json") asm.compress
    let names := names.map fun (i, k) => Json.arr #[.str (toString i), .str (asmName k)]
    IO.FS.writeFile (System.FilePath.mk dir / "names.json") (Json.arr names.toArray).compress
    let mut entries := #[]
    for (i, facts) in declarations do
      match Json.parse facts with
      | .ok facts => entries := entries.push (Json.arr #[.str (toString i), facts])
      | .error e => IO.eprintln s!"declaration of {i}: {e}"; return 1
    IO.FS.writeFile (System.FilePath.mk dir / "declarations.json") (Json.arr entries).compress
    return 0
