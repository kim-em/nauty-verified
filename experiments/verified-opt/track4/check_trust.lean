/-
Trust check for track 4 (the gcc-compiled dense ELF, proved in Kraken).

Imports `Track4.Final.Dense` and checks its environment:

1. No module under `Track4` declares an axiom.
2. Every constant declared in a `Track4` module (and, transitively, everything it uses, including
   NautyVerified's specification and Kraken) depends only on `propext`, `Classical.choice` and
   `Quot.sound`. This rules out `sorry`, `native_decide` and axioms added by metaprograms.
3. The end-to-end theorems exist under their documented names, and each one's axiom closure is
   printed, as `#print axioms` would.

Run via check_trust.sh in this directory, which sets up Kraken and builds first.
Adapted from scripts/check_trust.lean.
-/
import Lean

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def endToEndTheorems : List Name := [
  `Track3.dense_elf_correct,
  `Track4.Final.dense_elf_correct,
  `Track4.Final.dense_correct,
  `Track4.Final.dense_correct_of_leaves,
  `Track4.Final.dense_correct_of_nodes,
  `Track4.Fn.NautyBody.dense_nauty_spec,
  `Track4.Fn.Harness.Main.dense_main_spec,
  `Track4.Fn.Harness.Top.dense_correct_of_main,
  `Track4.Dense.dense_load]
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

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Track4.Final.Dense }] {} (trustLevel := 0)
  let mut failures : Array String := #[]
  let mut walk : Walk := {}
  let mut checked := 0
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Track4).isPrefixOf mod do continue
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
  for t in endToEndTheorems do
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
