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
-/
import Lean

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Track 1 (opt/track1) states its end-to-end claim at the source level, for gcc-compiled
C: the six theorems of `Statement/Source.lean`, and the kernel-checked equations that make
their Clight the output of CompCert4Lean's SimplExpr and SimplLocals on the linked Csyntax.
The CompCert-backend theorems (`*_binary_correct`, `*_compiled_binary_correct`,
`*_compiles_and_is_correct`) are frozen at git tag `track1-blk-backend` (5a02aae0) and are
not part of this build. -/
def endToEndTheorems : List Name := [
  `NautyVerified.Statement.densenauty_source_correct,
  `NautyVerified.Statement.densenauty_source_shim_calls_ok,
  `NautyVerified.Statement.densenauty_source_reference_exists,
  `NautyVerified.Statement.sparsenauty_source_correct,
  `NautyVerified.Statement.sparsenauty_source_shim_calls_ok,
  `NautyVerified.Statement.sparsenauty_source_reference_exists,
  `NautyVerified.Source.dense.link_eq,
  `NautyVerified.Source.dense.clight_eq,
  `NautyVerified.Source.dense.locals_eq,
  `NautyVerified.Source.sparse.link_eq,
  `NautyVerified.Source.sparse.clight_eq,
  `NautyVerified.Source.sparse.locals_eq]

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
  IO.println "track 1: end-to-end claims are the source-level theorems (Statement/Source.lean); \
    the CompCert-backend binary theorems are frozen at git tag track1-blk-backend (5a02aae0)"
  let env ← importModules #[{ module := `NautyVerified }] {} (trustLevel := 0)
  let mut failures : Array String := #[]
  let mut walk : Walk := {}
  let mut checked := 0
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`NautyVerified).isPrefixOf mod do continue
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
