import NautyVerified.Source.Dense
import NautyVerified.Exec.Interp
import NautyVerified.Source.Sparse

/-! `nvInterp [--sparse]`: run the pinned Clight of the linked dense program
(`dense.locals`), or with `--sparse` of the linked sparse program
(`sparse.locals`), in the interpreter, reading the harness input from standard
input and writing its output as the native build's `io_stdio.c` does. With
`--chunk N`, each `nv_sysread` returns at most `N` bytes (default 32768, the
buffer's size), to exercise the buffer refills on short inputs. -/

open NautyVerified NautyVerified.Exec

def main (args : List String) : IO UInt32 := do
  let prog := if args.contains "--sparse" then Source.sparse.locals else Source.dense.locals
  let chunk := match args.dropWhile (· != "--chunk") with
    | _ :: n :: _ => n.toNat?.getD 32768
    | _ => 32768
  let text ← (← IO.getStdin).readToEnd
  let input := text.toUTF8.toList.map fun b => (b.toNat : Int)
  let put (out : Array Int) : IO Unit := do
    let stdout ← IO.getStdout
    stdout.write (ByteArray.mk (out.map fun b => b.toNat.toUInt8))
    stdout.flush
  match runProgram prog input 2000000000 chunk with
  | none => IO.eprintln "nvInterp: no initial state"; return 1
  | some (.done code out steps) =>
      put out
      IO.eprintln s!"nvInterp: exit {code} after {steps} steps"
      return 0
  | some (.stuck w out steps) =>
      put out
      IO.eprintln s!"nvInterp: stuck at {w} after {steps} steps"; return 1
  | some (.outOfFuel _) => IO.eprintln "nvInterp: out of fuel"; return 1
