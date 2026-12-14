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

With the argument `sparse` (`lake env lean --run check_trust.lean sparse`), the same checks for
`Track4.Final.Sparse` (the sparse ELF). Until `Track4.Final.sparse_elf_correct` exists, the
sparse theorems still to be proved (`sparsePending`) are reported as pending rather than
missing; once it exists, every one of them is required. With `sparse-final`, they are required
regardless. With no argument, the dense check, unchanged. On branch opt/track3 the sparse check
imports `Track4.Track3.Sparse` (track 4's `Track4.Final.Sparse` plus the `Track3.sparse_elf_correct`
alias).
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

/-- The sparse theorems that exist today: the reduction and everything already plugged into it. -/
def sparseTheorems : List Name := [
  `Track3.sparse_elf_correct,
  `Track4.Final.sparse_correct_of_components,
  `Track4.Final.nauty_all,
  `Track4.Final.sparse_bundle,
  `Track4.Sp.Dispatch.sparseDispatchFull,
  `Track4.Sp.Fn.NautyBody.sparse_nauty_spec,
  `Track4.Sp.Search.nodes_all,
  `Track4.Sp.Fn.Emit.sparse_userautom,
  `Track4.Sp.Fn.sparse_distvals_spec,
  `Track4.Sp.Fn.Harness.Top.sparse_correct_of_main,
  `Track4.Sparse.sparse_load]

/-- The sparse theorems still to be proved (required once `sparse_elf_correct` exists). -/
def sparsePending : List Name := [
  `Track4.Final.sparse_elf_correct,
  `Track4.Final.sparse_correct,
  `Track4.Sp.Fn.Harness.Main.sparse_main_spec,
  `Track4.Sp.Fn.Harness.SN.sparse_sparsenauty_spec,
  `Track4.Sp.Fn.sparse_refine_sg_spec,
  `Track4.Sp.Fn.Sortints.sortints_spec,
  `Track4.Sp.Fn.Sortindirect.sortindirect_spec]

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
  let sparse := args.contains "sparse" || args.contains "sparse-final"
  let requireAll := args.contains "sparse-final"
  initSearchPath (← findSysroot)
  let root := if sparse then `Track4.Track3.Sparse else `Track4.Final.Dense
  let env ← importModules #[{ module := root }] {} (trustLevel := 0)
  let finalDone := env.contains `Track4.Final.sparse_elf_correct
  let theorems := if sparse then sparseTheorems ++ sparsePending else endToEndTheorems
  let mut pending : Array Name := #[]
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
  for t in theorems do
    unless env.contains t do
      if sparse && sparsePending.contains t && !(finalDone || requireAll) then
        pending := pending.push t
        continue
      failures := failures.push s!"end-to-end theorem {t} is missing"
      continue
    let axs := ((({} : Walk).visit env t).axioms.map (·.1)).qsort Name.lt
    IO.println s!"{t}: {axs.toList}"
    for ax in axs do
      unless allowedAxioms.contains ax do
        failures := failures.push s!"end-to-end theorem {t} depends on {ax}"
  if failures.isEmpty then
    IO.println s!"trust check passed: {checked} constants, axioms {walk.axioms.toList.map (·.1)}"
    unless pending.isEmpty do
      IO.println s!"sparse theorems pending (not yet proved): {pending.toList}"
    return 0
  for f in failures do
    IO.eprintln s!"error: {f}"
  return 1
