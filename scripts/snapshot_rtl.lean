import NautyVerified.Build.DenseRTL
import NautyVerified.Build.SparseRTL
import NautyVerified.Build.RTLSnapshot

/-! Write the per-function RTL snapshots that the allocation certificates read
(see `NautyVerified/Build/RTLSnapshot.lean`). Run from the repository root after
building the two RTL modules:

```sh
lake build NautyVerified.Build.DenseRTL NautyVerified.Build.SparseRTL
lake env lean scripts/snapshot_rtl.lean
```

A file is rewritten only when its function's RTL changed, so the next `lake build`
re-checks only those functions' certificates. Dense functions whose body equals
a sparse function's are certified through the sparse certificate
(`DenseAllocation/Shared.lean`) and get no snapshot of their own. -/

open Lean Elab Command NautyVerified.Build.RTLSnapshot

/-- `naugraph:bestcell` ↦ `NaugraphBestcell`, `refine_sg` ↦ `RefineSg`. -/
def moduleStem (key : String) : String :=
  String.join <| (key.splitOn ":" |>.flatMap (·.splitOn "_")).map String.capitalize

/-- The internal functions of a retained program: global name suffix and body. -/
def internals (env : Environment) (globalPrefix : Name) : Array (Name × Expr × Expr) := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless globalPrefix.isPrefixOf n && n != globalPrefix do continue
    let .str p _ := n | continue
    unless p == globalPrefix do continue
    let some v := ci.value? | continue
    -- `Gfun (Internal f)`: keep internal functions only.
    unless v.isAppOf ``CompCert4Lean.Common.AST.globdef.Gfun do continue
    let fd := v.appArg!
    unless fd.isAppOf ``CompCert4Lean.Common.AST.fundef.Internal do continue
    out := out.push (n.replacePrefix globalPrefix .anonymous, v, fd.appArg!)
  return out

def writeSnapshots (dir : System.FilePath) (origin : String) (snapPrefix : Name)
    (fns : Array (Name × Expr × Expr)) : IO (Nat × Nat) := do
  IO.FS.createDirAll dir
  let mut changed := 0
  let mut keep : Std.HashSet String := {}
  for (key, v, _) in fns do
    let file := dir / s!"{moduleStem (key.toString (escape := false))}.lean"
    if keep.contains file.toString then throw <| .userError s!"two functions map to {file}"
    keep := keep.insert file.toString
    let .ok src := moduleSource (snapPrefix ++ key) origin v
      | throw <| .userError s!"cannot encode {key}"
    if ← file.pathExists then
      if (← IO.FS.readFile file) == src then continue
    IO.FS.writeFile file src
    changed := changed + 1
  for entry in ← dir.readDir do
    if entry.path.extension == some "lean" && !keep.contains entry.path.toString then
      IO.FS.removeFile entry.path
      IO.println s!"removed stale {entry.path}"
  return (fns.size, changed)

run_cmd do
  let env ← getEnv
  let sparse := internals env `NautyVerified.Build.sparseRTL.live.global
  let sparseBodies : Std.HashSet Expr := sparse.foldl (fun s (_, _, f) => s.insert f) {}
  let dense := (internals env `NautyVerified.Build.denseRTL.live.global).filter
    fun (_, _, f) => !sparseBodies.contains f
  let root := System.FilePath.mk "NautyVerified/Build/Snapshot"
  let (n, c) ← writeSnapshots (root / "Sparse") "sparseRTL.live" `NautyVerified.Build.sparseSnap.global sparse
  logInfo m!"sparse: {n} snapshots, {c} rewritten"
  let (n, c) ← writeSnapshots (root / "Dense") "denseRTL.live" `NautyVerified.Build.denseSnap.global dense
  logInfo m!"dense: {n} snapshots, {c} rewritten"
