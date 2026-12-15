/-
Trust check for the NautyVerified development.

Imports the proof library rooted at `NautyVerified` and checks its environment:

1. No module under `NautyVerified` declares an axiom.
2. Every constant declared in a `NautyVerified` module depends only on the
   axioms `propext`, `Classical.choice` and `Quot.sound`. This rules out
   `sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`,
   `Lean.trustCompiler`), axioms introduced by metaprograms through `addDecl`,
   and any axiom picked up from a dependency.
3. The end-to-end theorems still exist under their documented names, so a
   rename cannot silently shrink what this check covers, and each one's own
   axiom closure is printed, as `#print axioms` would.

Run via scripts/check_trust.sh, which builds first so the check never reads
stale artifacts.

With `--hybrid DIR`, the check also imports every module in `DIR` (the module
directory built by `experiments/hybrid/check.sh`, which is outside the Lake
library because it depends on the linked ELFs and on Kraken). It then applies
rules 1–3 to the constants of those modules and to the track-2 end-to-end
theorems.
-/
import Lean

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def endToEndTheorems : List Name := [
  `NautyVerified.Statement.densenauty_binary_correct,
  `NautyVerified.Statement.densenauty_shim_calls_ok,
  `NautyVerified.Statement.densenauty_reference_exists,
  `NautyVerified.Build.denseLTL.allocation_eq,
  `NautyVerified.Build.dense_compile_eq,
  `NautyVerified.Statement.densenauty_compiled_binary_correct,
  `NautyVerified.Statement.densenauty_compiles_and_is_correct,
  `NautyVerified.Statement.sparsenauty_binary_correct,
  `NautyVerified.Statement.sparsenauty_shim_calls_ok,
  `NautyVerified.Statement.sparsenauty_reference_exists,
  `NautyVerified.Statement.sparsenauty_compiles_and_is_correct_of_backend,
  `NautyVerified.Build.sparseLTL.allocation_eq,
  `NautyVerified.Build.sparse_compile_eq,
  `NautyVerified.Statement.sparsenauty_compiled_binary_correct,
  `NautyVerified.Statement.sparsenauty_compiles_and_is_correct]

/-- The track-2 end-to-end theorems, checked with `--hybrid`. -/
def hybridTheorems : List Name := [
  `NautyVerified.Hybrid.densenauty_track2,
  `NautyVerified.Hybrid.densenauty_track2_correct,
  `NautyVerified.Hybrid.densenauty_track2_shim_calls_ok,
  `NautyVerified.Hybrid.densenauty_track2_reference_exists,
  `NautyVerified.Hybrid.Abi.leaf_bridge,
  `NautyVerified.Hybrid.Abi.external_bridge,
  `NautyVerified.Hybrid.Sparse.sparsenauty_track2,
  `NautyVerified.Hybrid.Sparse.sparsenauty_track2_correct,
  `NautyVerified.Hybrid.Sparse.sparsenauty_track2_shim_calls_ok,
  `NautyVerified.Hybrid.Sparse.sparsenauty_track2_reference_exists,
  `NautyVerified.Hybrid.Sparse.leaf_bridge]

structure Walk where
  visited : NameHashSet := {}
  /-- Each axiom found, with the first root constant that reached it. -/
  axioms : Array (Name × Name) := #[]

/-- Walk the transitive dependencies of `root` (through types and bodies),
recording every axiom. `visited` is shared across roots, so a full sweep
touches each constant in the environment once. -/
def Walk.visit (env : Environment) (w : Walk) (root : Name) : Walk := Id.run do
  let mut w := w
  let mut stack : Array Name := #[root]
  while _ : stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if w.visited.contains n then continue
    w := { w with visited := w.visited.insert n }
    let some info := env.find? n | continue
    if info matches .axiomInfo _ then
      w := { w with axioms := w.axioms.push (n, root) }
    for dep in info.getUsedConstantsAsSet do
      unless w.visited.contains dep do
        stack := stack.push dep
    if let .inductInfo v := info then
      for ctor in v.ctors do
        unless w.visited.contains ctor do
          stack := stack.push ctor
  return w

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let hybrid : List Name ← match args with
    | [] => pure []
    | ["--hybrid", dir] => do
      let files ← System.FilePath.readDir dir
      -- The *Decode modules are the parser's output under Kraken's nightly
      -- toolchain. Their content enters the checked modules only through the
      -- printed ASTs, which are compared with them by `rfl` in that toolchain.
      let parserOnly := [`Decode, `SparseDecode, `ZeroDecode, `CellsDecode, `TrivDecode, `CoreDecode, `BcDecode, `IaDecode, `PsDecode, `PuDecode, `SgDecode, `BsDecode, `SparsePuDecode, `CaDecode, `SparseCaDecode, `IgDecode]
      pure <| ((files.filter (·.path.extension == some "olean")).toList.map fun f =>
        (f.path.fileStem.getD "").toName).filter (!parserOnly.contains ·)
    | _ => throw <| IO.userError "usage: check_trust [--hybrid MODULE_DIR]"
  let imports := #[{ module := `NautyVerified : Import }] ++ hybrid.toArray.map ({ module := · })
  let env ← importModules imports {} (trustLevel := 0)
  let mut failures : Array String := #[]
  let mut walk : Walk := {}
  let mut checked := 0
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`NautyVerified).isPrefixOf mod || hybrid.contains mod do continue
    for c in env.header.moduleData[i]!.constNames do
      if let some (.axiomInfo _) := env.find? c then
        failures := failures.push s!"module {mod} declares axiom {c}"
      walk := walk.visit env c
      checked := checked + 1
  for (ax, root) in walk.axioms do
    unless allowedAxioms.contains ax do
      failures := failures.push s!"disallowed axiom {ax}, first reached from {root}"
  -- Report each end-to-end theorem's own axiom closure, the analogue of
  -- `#print axioms`, so the README's claim is checked theorem by theorem.
  for t in endToEndTheorems ++ (if hybrid.isEmpty then [] else hybridTheorems) do
    unless env.contains t do
      failures := failures.push s!"end-to-end theorem {t} is missing"
      continue
    let axs := ((({} : Walk).visit env t).axioms.map (·.1)).qsort Name.lt
    IO.println s!"{t}: {axs.toList}"
    for ax in axs do
      unless allowedAxioms.contains ax do
        failures := failures.push s!"end-to-end theorem {t} depends on {ax}"
  if failures.isEmpty then
    IO.println s!"trust check passed: {checked} constants, axioms {walk.axioms.toList.map (·.1)}"
    return 0
  for f in failures do
    IO.eprintln s!"error: {f}"
  return 1
