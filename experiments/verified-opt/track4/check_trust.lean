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

With `--dump-elf FILE` (dense or sparse), also: check that the type of `Track3.dense_elf_correct`
(`Track3.sparse_elf_correct`) mentions `Track4.Dense.denseElf` (`Track4.Sparse.sparseElf`), read
that constant's bytes from its value in the imported environment (`readElf`), and write them to
FILE, so check_trust.sh can hash the bytes the theorem is about without re-parsing the sources.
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

/-! ## The ELF bytes, read from the kernel term

`readElf` evaluates a `List UInt8` term by a small machine that accepts only the shapes the
generator's sources elaborate to, and fails on anything else:

* `c`, a constant under the flavour's namespace that is a safe definition of type `List UInt8`
  without universe parameters: its value;
* `@HAppend.hAppend (List UInt8) (List UInt8) (List UInt8) appendInst a b` (`a ++ b`): `a`, then `b`;
* `@List.cons UInt8 x xs` with `x` a byte literal (`byteLit?`): `x`, then `xs`; `@List.nil UInt8`;
* `let y : List UInt8 := v; b` and the variable `y` in `b`: `b` with `y` replaced by `v`. A long
  list literal `[x₁, ..., xₙ]` elaborates to these lets (the `%[ ... | ... ]` macro in
  `Init/NotationExtra.lean` splits it in halves to bound the term's depth).

Metadata nodes (`Expr.mdata`) are skipped. The machine keeps an explicit stack, so the length of
the list does not bound its recursion depth. -/

/-- `List UInt8`. -/
def listU8 : Expr := mkApp (.const ``List [Level.zero]) (.const ``UInt8 [])

/-- The instance `a ++ b` on `List UInt8` elaborates to: `@instHAppendOfAppend (List UInt8) (@List.instAppend UInt8)`. -/
def appendInst : Expr :=
  mkApp2 (.const ``instHAppendOfAppend [Level.zero]) listU8
    (mkApp (.const ``List.instAppend [Level.zero]) (.const ``UInt8 []))

/-- The byte `n` if `e` is the literal `(n : UInt8)` with `n < 256`, as `0x..` elaborates:
`@OfNat.ofNat UInt8 n (@UInt8.instOfNat n)`. -/
def byteLit? (e : Expr) : Option UInt8 :=
  match e.getAppArgs with
  | #[_, .lit (.natVal n), _] =>
    let lit := Expr.lit (.natVal n)
    if n < 256 && e == mkApp3 (.const ``OfNat.ofNat [Level.zero]) (.const ``UInt8 []) lit
        (mkApp (.const ``UInt8.instOfNat []) lit) then
      some n.toUInt8
    else none
  | _ => none

/-- The error for a term `readElf` does not accept, in the value of `src`. -/
def unsupported (e : Expr) (src : Name) : Except String ByteArray :=
  .error s!"unsupported term {(toString e).take 300} in {src}"

/-- A term with the values of its let-bound variables, innermost first (`.bvar i` is the `i`th). -/
inductive Clo where
  | mk (e : Expr) (ctx : List Clo)
  deriving Inhabited

/-- The bytes of the constant `elf`, read from its value (see above); every constant unfolded must
be under `pfx`. Errors name the unsupported term and the constant it occurs in. -/
def readElf (env : Environment) (pfx elf : Name) : Except String ByteArray := Id.run do
  let mut out : ByteArray := .empty
  -- The terms still to be read, the next one on top, each with the constant it occurs in.
  let mut stack : Array (Clo × Name) := #[(.mk (.const elf []) [], elf)]
  while _ : stack.size > 0 do
    let (Clo.mk e ctx, src) := stack.back!
    stack := stack.pop
    if out.size > 1 <<< 26 then return .error s!"{elf} is longer than {1 <<< 26} bytes"
    match e with
    | .mdata _ b => stack := stack.push (.mk b ctx, src)
    | .const c [] =>
      unless pfx.isPrefixOf c do return .error s!"unsupported constant {c} (not under {pfx}) in {src}"
      let some (.defnInfo d) := env.find? c | return unsupported e src
      unless d.levelParams.isEmpty && d.safety == .safe && d.type == listU8 do return unsupported e src
      stack := stack.push (.mk d.value [], c)
    | .bvar i =>
      let some v := ctx[i]? | return unsupported e src
      stack := stack.push (v, src)
    | .letE _ t v b _ =>
      unless t == listU8 do return unsupported e src
      stack := stack.push (.mk b (.mk v ctx :: ctx), src)
    | _ =>
      let args := e.getAppArgs
      if e.isAppOfArity ``HAppend.hAppend 6 && e.getAppFn == .const ``HAppend.hAppend [Level.zero, Level.zero, Level.zero]
          && args[0]! == listU8 && args[1]! == listU8 && args[2]! == listU8 && args[3]! == appendInst then
        stack := stack.push (.mk args[5]! ctx, src) |>.push (.mk args[4]! ctx, src)
      else if e.isAppOfArity ``List.cons 3 && e.getAppFn == .const ``List.cons [Level.zero]
          && args[0]! == .const ``UInt8 [] then
        let some x := byteLit? args[1]! | return .error s!"unsupported byte {args[1]!} in {src}"
        out := out.push x
        stack := stack.push (.mk args[2]! ctx, src)
      else if e != .app (.const ``List.nil [Level.zero]) (.const ``UInt8 []) then
        return unsupported e src
  return .ok out

def main (args : List String) : IO UInt32 := do
  let sparse := args.contains "sparse" || args.contains "sparse-final"
  let requireAll := args.contains "sparse-final"
  let dumpElf? ← match args.dropWhile (· != "--dump-elf") with
    | [] => pure none
    | [_] => throw (IO.userError "--dump-elf needs a FILE")
    | _ :: file :: _ => pure (some file)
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
  if let some file := dumpElf? then
    let (thm, elf, pfx) := if sparse then (`Track3.sparse_elf_correct, `Track4.Sparse.sparseElf, `Track4.Sparse)
      else (`Track3.dense_elf_correct, `Track4.Dense.denseElf, `Track4.Dense)
    -- The theorem is about the ELF constant: it occurs in its statement.
    if let some info := env.find? thm then
      unless info.type.getUsedConstants.contains elf do
        failures := failures.push s!"the statement of {thm} does not mention {elf}"
    else failures := failures.push s!"{thm} not found"
    match readElf env pfx elf with
    | .ok bytes =>
      IO.FS.writeBinFile file bytes
      IO.println s!"ELF bytes from the kernel term: {bytes.size} bytes, written to {file}"
    | .error msg => failures := failures.push msg
  if failures.isEmpty then
    IO.println s!"trust check passed: {checked} constants, axioms {walk.axioms.toList.map (·.1)}"
    unless pending.isEmpty do
      IO.println s!"sparse theorems pending (not yet proved): {pending.toList}"
    return 0
  for f in failures do
    IO.eprintln s!"error: {f}"
  return 1
