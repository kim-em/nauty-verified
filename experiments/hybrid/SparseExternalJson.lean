import SparseExternalProgram

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an output path for the assembly interchange")
  IO.FS.writeFile path (← IO.ofExcept NautyVerified.Hybrid.Sparse.compileExternalJson).compress
